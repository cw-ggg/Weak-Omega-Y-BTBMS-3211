import R5WSmallLettersSupport
import R5WPricesCheck

/-! 在有限多段中找一处真实分解。检查只读数码，不读模型内的名。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WSmallLetters
open R5WInternal R5WCode R5WKeys R5WPrices R5WHistory OneY.PairPTO.ACA
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)
  {n j : Nat} {f g : Raw.Func}

abbrev pivot (r : N) (j : Nat) := R.S (R.S (R.S (len R (tapeCap R r j))))

def Shape (j : Nat) (r w : N) :=
  let k := pivot R r j
  let v := get R w k
  w = tapeCap R r j ∨ (k < len R w ∧ Agree R w (tapeCap R r (j+1)) k ∧
    (R.left v = R.zero ∨ R.left v = R.S R.one) ∧ R.right v ≤ r ∧
    ∀ i < len R w, R.right (get R w i) ≤ r → R.right (get R w i) ≤ R.right v)

def Witness (n : Nat) (r w : N) := ∃ j ≤ n, Shape R j r w

def Check (n : Nat) (x : N) := ∀ k < len R (R5WHistory.index R x),
  let v := get R (R5WHistory.index R x) k
  ∀ t < len R (R.right v), ¬t < R.left v → ∀ i < len R (get R (R.right v) t),
    Witness R n t (expr R (R.right (get R (get R (R.right v) t) i)))

theorem shape_pr (j : Nat) : R5WInternal.Reads (fun A => Shape A j) := by
  intro _ _ r w
  have e : Raw.PR expr := compute_pr _ _
  have a := e.comp (cap_pr j r)
  have k := (len_pr a).succ.succ.succ
  have v := get_pr w k
  have z := Raw.PR.id.left
  have y := (get_pr (w.comp z) Raw.PR.id.right).right
  have t := (((r.comp z).lt y).neg.imp (((v.comp z).right.lt y).neg)).allBound (len_pr w)
  refine ((w.eq a).or ((k.lt (len_pr w)).and ((agree_pr w (e.comp (cap_pr (j+1) r)) k).and
    (((v.left.eq Raw.PR.zero).or (v.left.eq Raw.PR.zero.succ.succ)).and ((r.lt v.right).neg.and t))))).of_iff ?_
  intro M _ _ V B u
  simp only [Shape,not_lt,B.left_pair,B.right_pair];rfl

theorem witness_pr (n : Nat) : R5WInternal.Reads (fun A => Witness A n) := by
  induction n with
  | zero =>
    intro _ _ r w
    exact (shape_pr 0 r w).of_iff (by intros; simp [Witness])
  | succ n ih =>
    intro _ _ r w
    refine ((ih r w).or (shape_pr (n+1) r w)).of_iff ?_
    intro M _ _ V B u
    constructor
    · rintro (⟨j,h,a⟩|a)
      · exact ⟨j,h.step,a⟩
      exact ⟨_,le_rfl,a⟩
    rintro ⟨j,h,a⟩
    rcases h.eq_or_lt with rfl|l
    · exact .inr a
    exact .inl ⟨j,Nat.le_of_lt_succ l,a⟩

theorem check_pr (n : Nat) : Raw.PRPred (fun A => Check A n) := by
  have z := Raw.PR.id.left
  have y := Raw.PR.id.right
  have v := get_pr (index_pr.comp z) y
  have c := get_pr (v.comp z).right y
  have w := (show Raw.PR expr from compute_pr _ _).comp (get_pr (c.comp z) y).right
  have hit := ((y.lt (v.comp z).left).neg).imp ((witness_pr n z.right w).allBound (len_pr c))
  refine ((hit.allBound (len_pr v.right)).allBound (len_pr index_pr)).of_iff ?_
  intro M _ _ V B u
  simp only [Check,B.left_pair,B.right_pair]
end
end R5WSmallLetters
