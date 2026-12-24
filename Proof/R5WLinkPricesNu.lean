import R5WLinkPricesScan

/-! 标准列上无严格较大后项的读法给出原版 nu。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5WLinkPrices
open R5WInternal R5WCode R5WChanges R5WPrices OneY.PairPTO.ACA BTBMS.Scan Classical
noncomputable section
variable {A : Type} [LinearOrder A] {n : Nat} {D : Decoder n} {c k : Nat} {u : Nat → A}

def pad (xs : List A) (i : Nat) : WithBot A := xs[i]?.map WithBot.some |>.getD ⊥

theorem cons_iff {xs ys : List A} {a b : A} :
    Diff (pad (a::xs)) (pad (b::ys)) ↔ a < b ∨ a = b ∧ Diff (pad xs) (pad ys) := by
  constructor
  · rintro ⟨_|i,p,l⟩
    · exact .inl (WithBot.coe_lt_coe.mp l)
    exact .inr ⟨WithBot.coe_eq_coe.mp (p 0 (Nat.succ_pos i)),i,fun j h => p _ (Nat.succ_lt_succ h),l⟩
  rintro (h|⟨rfl,i,p,l⟩)
  · exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim,WithBot.coe_lt_coe.mpr h⟩
  refine ⟨i+1,?_,l⟩
  rintro (_|j) h
  · rfl
  exact p j (Nat.lt_of_succ_lt_succ h)

theorem pad_iff (xs ys : List A) : Diff (pad xs) (pad ys) ↔ xs < ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact iff_of_false (R5WKeys.diff_irrefl _) (lt_irrefl _)
    | cons a ys => exact iff_of_true ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim,WithBot.bot_lt_coe a⟩ List.Lex.nil
  | cons a xs ih =>
    cases ys with
    | nil => exact iff_of_false (fun ⟨i,_,l⟩ => l.not_ge (by simp [pad])) (by intro h;cases h)
    | cons b ys => rw [cons_iff,List.cons_lt_cons_iff,ih]

theorem suffix_nu (r : R5WPrices.Reads StdM D c u k) (xs : List A) (a : Nat)
    (e : a + xs.length = k) (h : ∀ j, (b : j < xs.length) → u (a+j) = xs[j]) (i : Nat) :
    R5WPrices.word StdM D c u k (R5WPrices.count StdM D c k a + i) = pad (nu xs) i := by
  induction xs generalizing a i with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at e
    subst a
    rw [R5WPrices.word,dif_neg (Nat.not_lt.mpr (Nat.le_add_right _ _))]
    simp [nu,pad]
  | cons x xs ih =>
    simp only [List.length_cons] at e h
    have m := ih (a+1) (by omega) (fun j l => by rw [Nat.add_assoc,Nat.add_comm 1,h _ (by omega)];rfl)
    have b : a < k := by omega
    have f : u a = x := h 0 (by omega)
    have z : keep StdM D c k a ↔ ∀ y ∈ xs, y ≤ x := by
      rw [r.iff_keep b]
      constructor
      · intro t y g
        obtain ⟨j,l,rfl⟩ := List.getElem_of_mem g
        have q := t (a+(j+1)) (by omega) (by omega)
        rwa [h _ (by omega),f,List.getElem_cons_succ] at q
      intro t j z l
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l.le
      cases i with
      | zero => omega
      | succ i => rw [h _ (by omega),f,List.getElem_cons_succ];exact t _ (List.getElem_mem _)
    have step : R5WPrices.count StdM D c k (a+1) =
        if keep StdM D c k a then R5WPrices.count StdM D c k a + 1 else R5WPrices.count StdM D c k a := by
      unfold R5WPrices.count
      rw [show a+1 = StdM.S a from rfl,R5WBlocks.Scan.step,sees];rfl
    by_cases v : keep StdM D c k a
    · rw [if_pos v] at step
      rw [nu_cons_of_le (z.mp v)]
      cases i with
      | zero => rw [Nat.add_zero,at_keep StdM D u b v,f];rfl
      | succ i => rw [show ∀ n, n + (i+1) = n + 1 + i from fun _ => by omega,← step,m];rfl
    rw [if_neg v] at step
    have w := mt z.mpr v
    push Not at w
    rw [nu_cons_of_lt w,← step,m]
end
end R5WLinkPrices
