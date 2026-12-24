import R5WLetterRows
import R5WSmallLettersCompare
/-! 原程序尾项可增加的逐格检查。同时核对文字定位、物理列与一空出口。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5WLetterRows
open R5WInternal R5WCode R5WKeys R5WHistory OneY.PairPTO.ACA
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)
  {n j : Nat} {f g : Raw.Func}

def lit : Nat → N := Nat.rec R.zero (fun _ k => R.S k)

def dbl (r : N) := let a := R.pair (R.S r) R.zero
  R.S (R.pair (R.S (R.pair R.zero a)) a)

def Small (r c : N) := R.right (get R c R.zero) = R.zero ∧
  (len R c = R.one ∨ ∃ p < r, Parent R c R.one p)

def Cut (d r u : N) := d ≤ len R u ∧ (∀ k < d, get R u k = dbl R r) ∧
  (d < len R u → Parent R (get R u d) R.zero r) ∧
  ∀ k < len R u, d ≤ k → Parent R (get R u k) R.zero r → Small R r (get R u k)

def Fits (n : Nat) (r u : N) := ∃ j ≤ n,
  R5WSmallLetters.Shape R j r (expr R u) ∧ Cut R (lit R j) r u

def Check (n : Nat) (x : N) := ∀ k < len R (R5WHistory.index R x),
  let v := get R (R5WHistory.index R x) k
  ∀ t < len R (R.right v), ¬t < R.left v → ∀ i < len R (get R (R.right v) t),
    Fits R n t (R.right (get R (get R (R.right v) t) i))

theorem lit_pr (j : Nat) : Raw.PR (fun A _ => lit A j) := by
  induction j with
  | zero => exact Raw.PR.zero
  | succ j ih => exact ih.succ

theorem small_pr (r : Raw.PR f) (c : Raw.PR g) : Raw.PRPred (fun A z => Small A (f A z) (g A z)) := by
  have p := (parent_pr (c.comp Raw.PR.id.left) Raw.PR.zero.succ Raw.PR.id.right).exBound r
  refine (((get_pr c Raw.PR.zero).right.eq Raw.PR.zero).and (((len_pr c).eq Raw.PR.zero.succ).or p)).of_iff ?_
  intro M _ _ V B z
  simp only [Small,B.left_pair,B.right_pair];rfl

theorem cut_pr (j : Nat) : R5WInternal.Reads (fun A => Cut A (lit A j)) := by
  intro _ _ r u
  have d := lit_pr j
  have z := Raw.PR.id.left
  have k := Raw.PR.id.right
  have c := get_pr (u.comp z) k
  have a := (r.comp z).succ.pair Raw.PR.zero
  have b := ((Raw.PR.zero.pair a).succ.pair a).succ
  have p := (c.eq b).allBound d
  have h := (d.lt (len_pr u)).imp (parent_pr (get_pr u d) Raw.PR.zero r)
  have t := ((k.lt d).neg.imp ((parent_pr c Raw.PR.zero (r.comp z)).imp
    (small_pr (r.comp z) c))).allBound (len_pr u)
  refine (((len_pr u).lt d).neg.and (p.and (h.and t))).of_iff ?_
  intro M _ _ V B x
  simp only [Cut,dbl,not_lt,B.left_pair,B.right_pair]

theorem fits_pr (n : Nat) : R5WInternal.Reads (fun A => Fits A n) := by
  have atJ (j : Nat) : R5WInternal.Reads (fun A r u => R5WSmallLetters.Shape A j r (expr A u) ∧
      Cut A (lit A j) r u) := by
    intro _ _ r u
    exact (R5WSmallLetters.shape_pr j r ((show Raw.PR expr from compute_pr _ _).comp u)).and (cut_pr j r u)
  induction n with
  | zero =>
    intro _ _ r u
    exact (atJ 0 r u).of_iff (by intros; simp [Fits])
  | succ n ih =>
    intro _ _ r u
    refine ((ih r u).or (atJ (n+1) r u)).of_iff ?_
    intro M _ _ V B z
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
  have w := (get_pr (c.comp z) y).right
  have hit := ((y.lt (v.comp z).left).neg).imp ((fits_pr n z.right w).allBound (len_pr c))
  refine ((hit.allBound (len_pr v.right)).allBound (len_pr index_pr)).of_iff ?_
  intro M _ _ V B u
  simp only [Check,B.left_pair,B.right_pair]
end
end R5WLetterRows
