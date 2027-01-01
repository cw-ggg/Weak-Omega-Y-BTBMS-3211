import R5ZLetterBound

/-! 从原始强词按所有 4 切开。块内其余数字严格大于分隔符，逐块比较等价于拼接后的比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
abbrev Word := List ℕ
abbrev Blocks := List Word
abbrev Earlier := List.Lex (α:=ℕ) (· < ·)
abbrev Before := List.Lex Earlier

def Pieces (w : Blocks) := ∀ d ∈ w, Double d

def splitDigit (x : ℕ) (p : Word × Blocks) : Word × Blocks :=
  if x = 4 then ([],(4 :: p.1) :: p.2) else (x :: p.1,p.2)

def cut4 (xs : Word) : Word × Blocks := xs.foldr splitDigit ([],[])

theorem cut4_cons (x : ℕ) (xs : Word) : cut4 (x :: xs) = splitDigit x (cut4 xs) := rfl

variable {s t : Expr} {d e r h : Word} {v w : Blocks}

theorem cut4_spec (l : ∀ i ∈ r, 4 ≤ i) (k : cut4 r = (h,w)) :
    (∀ i ∈ h, 4 < i) ∧ Pieces w ∧ r = h ++ w.flatten ∧ r.idxOf 4 = h.length := by
  induction r generalizing h w with
  | nil => simp [cut4] at k;obtain ⟨rfl,rfl⟩ := k; simp [Pieces]
  | cons a r ih =>
    obtain ⟨u,b,z⟩ : ∃ u b, cut4 r = (u,b) := ⟨_,_,rfl⟩
    obtain ⟨f,p,m,q⟩ := ih (fun i y => l i (List.mem_cons_of_mem _ y)) z
    simp only [cut4_cons,z,splitDigit] at k
    split at k
    · next a4 =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
        subst a
        refine ⟨by simp,?_,by simp [m],List.idxOf_cons_self⟩
        intro d y
        rcases List.mem_cons.mp y with rfl|y
        · exact ⟨_,rfl,f⟩
        exact p _ y
    next a4 =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
      refine ⟨?_,p,by simp [m],by rw [List.idxOf_cons_ne r a4,q];rfl⟩
      intro i y
      rcases List.mem_cons.mp y with rfl|y
      · exact lt_of_le_of_ne (l _ List.mem_cons_self) (Ne.symm a4)
      exact f i y

theorem Pieces.head (p : Pieces (d :: w)) : Double d := p d List.mem_cons_self

theorem Pieces.tail (p : Pieces (d :: w)) : Pieces w := fun _ y => p _ (List.mem_cons_of_mem _ y)

theorem Pieces.first (p : Pieces w) : w.flatten = [] ∨ ∃ l, w.flatten = 4 :: l := by
  cases w with
  | nil => exact .inl rfl
  | cons d w =>
    obtain ⟨r,rfl,_⟩ := p.head
    exact .inr ⟨_,rfl⟩

theorem append_strict (q : Pieces w) (g : ∀ i ∈ e, 4 < i) (k : Earlier d e) (t : Word) :
    Earlier (d ++ w.flatten) (e ++ t) := by
  induction k with
  | nil =>
    have b := g _ List.mem_cons_self
    rcases q.first with f|⟨_,f⟩ <;> rw [f]
    · exact .nil
    exact .rel b
  | rel k => exact .rel k
  | cons _ ih => exact .cons (ih fun _ y => g _ (List.mem_cons_of_mem _ y))

theorem flatten_strict (p : Pieces w) (q : Pieces v) (k : Before w v) : Earlier w.flatten v.flatten := by
  induction k with
  | nil =>
    obtain ⟨r,rfl,_⟩ := q.head
    exact .nil
  | rel k =>
    obtain ⟨r,rfl,_⟩ := p.head
    obtain ⟨t,rfl,y⟩ := q.head
    exact .cons (append_strict p.tail y (List.lex_cons_iff.mp k) _)
  | cons _ ih => exact (ih p.tail q.tail).append_left _ _

theorem compare_blocks (v w : Blocks) : Before v w ∨ v = w ∨ Before w v := by
  by_cases a : Before v w
  · exact .inl a
  by_cases b : Before w v
  · exact .inr (.inr b)
  exact .inr (.inl (Std.Trichotomous.trichotomous _ _ a b))

theorem flatten_order (p : Pieces w) (q : Pieces v) : Earlier w.flatten v.flatten ↔ Before w v := by
  refine ⟨fun h => ?_,flatten_strict p q⟩
  rcases compare_blocks w v with k|rfl|k
  · exact k
  · exact (List.lex_irrefl lt_irrefl _ h).elim
  exact (List.lex_asymm lt_asymm h (flatten_strict q p k)).elim

theorem append_iff (d : Word) : Earlier (d ++ r) (d ++ e) ↔ Earlier r e := by
  induction d with
  | nil => exact Iff.rfl
  | cons _ _ ih => exact List.lex_cons_iff.trans ih

def headWord (s : Expr) := Dynamics.take s (s.val.idxOf 4)
def chunks (s : Expr) := (cut4 (s.val.drop 2)).2

theorem decompose (u : Strong s) :
    (headWord s).val = 1 :: 2 :: (cut4 (s.val.drop 2)).1 ∧ Pieces (chunks s) ∧
    s.val = (headWord s).val ++ (chunks s).flatten ∧
    ((headWord s).val = [1,2] ∨ AllHigh (headWord s)) := by
  have l : ∀ i ∈ s.val.drop 2, 4 ≤ i := by
    intro i b
    obtain ⟨j,y,rfl⟩ := List.mem_drop_iff_getElem.mp b
    exact u.high (by omega) _
  obtain ⟨h,f,b⟩ : ∃ h f, cut4 (s.val.drop 2) = (h,f) := ⟨_,_,rfl⟩
  obtain ⟨k,p,g,x⟩ := cut4_spec l b
  have a : s.val = 1 :: 2 :: s.val.drop 2 := by obtain ⟨_,e⟩ := u.start;rw [e];rfl
  have y : s.val.idxOf 4 = h.length+2 := by
    rw [a,List.idxOf_cons_ne _ (by decide : 1 ≠ 4),List.idxOf_cons_ne _ (by decide : 2 ≠ 4),x]
  have z : (headWord s).val = 1 :: 2 :: h := by
    change s.val.take (s.val.idxOf 4) = _
    rw [y,a,g,List.take_succ_cons,List.take_succ_cons,List.take_left]
  rw [show chunks s = f by unfold chunks;rw [b]]
  refine ⟨by rw [b];exact z,p,by rw [z];exact a.trans (by rw [g];rfl),?_⟩
  by_cases eq : h = []
  · exact .inl (by rw [z,eq])
  refine .inr ⟨u.take (by have := List.length_pos_iff.mpr eq;omega) List.idxOf_le_length,?_⟩
  intro i hi w
  apply k
  have r : (headWord s).val[i] ∈ (headWord s).val.drop 2 := by
    apply List.mem_drop_iff_getElem.mpr
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    exact ⟨j,by change j+2 < len (headWord s);omega,rfl⟩
  rwa [show (headWord s).val.drop 2 = h by rw [z];rfl] at r
end R5Z.Letter
