import R5ZYZoneDirect
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

theorem four_at (h : Strong t) (l : 1 < j) (e : j < len t) (a : t.val[j] = 4) :
    (code t).Peak j second 1 ∧ ∀ ⦃g i⦄, 1 < i → ¬(code t) g i j := by
  let s := Dynamics.take t (j+1)
  have f : len s = j+1 := List.length_take.trans (min_eq_left e)
  have k : num s.val j = 4 := by change num (t.val.take _) _ = _;rw [num_take _ (by omega),val_num e,a]
  have u := h.take (by omega : 2 < j+1) e
  have y : Same (code s) (code t) (j+1) := by unfold s;rw [code_take];exact take_same _ _
  refine ⟨(four_peak u f k).transport (y (Nat.lt_succ_self _)),?_⟩
  intro g i l₀ b
  exact four_drop u f (by rw [←k];exact snip f) l l₀ ((y (Nat.lt_succ_self _)).mpr b)

def Low (A : Table) (x : ℕ) := ∀ ⦃g i⦄, A g i x → g = G

def Clear (t : Expr) (j : ℕ) := ∀ ⦃i x⦄, 1 < i → i < j → j ≤ x →
    (code t).Touch i x → (code t) second 1 i

theorem clear_high (h : Strong t) (y : Clear t j) (e : 1 < j) (p : ¬ Low (code t) j) :
    (code t) second 1 j := by
  by_contra f;apply p
  intro g a u
  rcases lt_trichotomy a 1 with r|rfl|r
  · exact (h.cross r e.le u).1
  · exact ((minG u).eq_or_lt.resolve_right
      (fun z => f (lower u (Loc.head _ _ _) (above_min h.toThin u z)))).symm
  have z := y r (lt u) le_rfl (touch u)
  exact ((minG u).eq_or_lt.resolve_right
      (fun w => f (Table.trans z u (above_min h.toThin u w)))).symm

theorem skip_clear (h : Strong t) (y : Clear t j) (e : 1 < j) (p : ¬ Low (code t) j) :
    Clear t (j+1) := by
  intro i x l₀ l k v
  rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|l
  case inr => exact y l₀ l (by omega) v
  exact clear_high h y e p

theorem no_touch (t : Expr) (u : i < j) (k : j ≤ x) (h : num t.val j ≤ num t.val i) :
    ¬ (code t).Touch i x := fun b => h.not_gt (larger ((code_order _).interval b u k))

theorem owner_at {pre : Word} (o : owner pre x = some m) (eq : t.val = (z ++ pre) ++ x :: l)
    (len₀ : 0 < z.length) :
    ∃ b, 0 < b ∧ b < (z ++ pre).length ∧ num t.val b = m ∧ m < x ∧
      ∀ i, b < i → i < (z ++ pre).length → x ≤ num t.val i := by
  obtain ⟨h,a,c,k,u⟩ := List.find?_eq_some_iff_append.mp o
  have y := congrArg List.reverse k
  simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at y
  let B := z ++ c.reverse
  have p : z ++ pre = B ++ m :: a.reverse := by rw [y,List.append_assoc]
  rw [p] at eq ⊢
  refine ⟨B.length,by simp [B];omega,by simp,
    at_append (w:=a.reverse ++ x :: l) (by rw [eq,List.append_assoc];rfl),of_decide_eq_true h,?_⟩
  intro i b r
  rw [eq,num,List.getElem?_append_left r,List.getElem?_append_right b.le]
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i-B.length ≠ 0)
  have w : j < a.reverse.length := by rw [List.length_append,List.length_cons] at r;omega
  rw [e,List.getElem?_cons_succ,List.getElem?_eq_getElem w]
  have f := u _ (List.mem_reverse.mp (List.getElem_mem w));simpa using f

theorem skipped {pre : Word} (o : owner pre x = some m)
    (eq : t.val = (z ++ pre) ++ x :: l) (len₀ : 0 < z.length) (neq : x ≠ m+1) :
    ¬ Low (code t) (z ++ pre).length := by
  obtain ⟨b,_,k,f,r,y⟩ := owner_at o eq len₀
  have w : (z ++ pre).length < len t := by rw [len,eq];simp
  have u := at_append eq
  intro v
  have c : (code t).Child b (z ++ pre).length := by
    refine ⟨under_digits k w ?_,?_⟩
    · intro i l m
      rcases m.eq_or_lt with rfl|q
      · omega
      have := y _ l q;omega
    intro i z b;have := larger b;have := y i z b.lt;omega
  have p := lowest c v
  let n := (z ++ pre).length
  have y₀ : len (Dynamics.take t (n+1)) = n+1 := List.length_take.trans (min_eq_left w)
  have s : Same (code (Dynamics.take t (n+1))) (code t) (n+1) := by rw [code_take];exact take_same _ _
  have v := low_digit y₀ (p.transport (s.symm (Nat.lt_succ_self _)))
  change num (t.val.take (n+1)) n = num (t.val.take (n+1)) _ + 1 at v
  rw [num_take _ (Nat.lt_succ_self _),num_take _ (Nat.lt_succ_of_lt k)] at v
  exact neq (u.symm.trans (v.trans (congrArg Nat.succ f)))

end R5ZYZone
