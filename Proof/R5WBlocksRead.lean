import R5WInternalGraphs
import R5WSeed

/-! Count the roots by a single program at every internal index. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5WBlocks
open R5WInternal R5WCode OneY.PairPTO.ACA Geo Second Classical
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)

theorem number_fn {f : Raw.Func} (h : Raw.PR f) : Fn R.M (f R) := by
  obtain ⟨c,_,r⟩ := h
  apply R.M.graph
  intro a b ha hb
  exact (R.run_def c ha hb).of_eq fun i => (R.run_iff (r R (a i))).trans eq_comm

theorem zero_le (i : N) : R.zero ≤ i := by rw [R.z]; exact R.M.zero i

theorem next {i j : N} : R.S i ≤ j ↔ i < j := by rw [R.s]; exact R.M.next _ _
theorem lt_next {i j : N} : i < R.S j ↔ i ≤ j := by rw [R.s]; exact R.M.lt_next_iff

theorem induction_num {P : N → Prop} (a : Ad R.M P) (z : P R.zero)
    (s : ∀ i, P i → P (R.S i)) : ∀ i, P i := by
  rw [R.z] at z
  rw [R.s] at s
  exact R.M.ind a z s

structure Scan where
  hit : Raw.Pred
  test : Raw.PRPred hit

namespace Scan
variable (A : Scan)

def sees (x i : N) := A.hit R (R.pair x i)

def tick : Raw.Func := fun B z =>
  let p := B.right z
  if A.sees B (B.left z) (B.left p) then B.S (B.right p) else B.right p

theorem tick_pr : Raw.PR A.tick := by
  obtain ⟨c,hc,ok⟩ := A.test.pre (Raw.PR.id.left.pair Raw.PR.id.right.left)
  obtain ⟨d,hd,rd⟩ := Raw.PR.id.right.right
  refine ⟨.comp PA.add (.pair d (Raw.bit c)),⟨PA.add_pr,hd,Raw.bit_noSearch hc⟩,?_⟩
  intro M _ _ V B z
  have eq := (B.bit_iff c hc z).trans (ok B z)
  let P := PA.numbers B.toRaw
  unfold tick
  dsimp only
  split
  · next a =>
    rw [B.comp_eval (B.pair_eval (rd B z) (eq.mpr a)), B.run_iff (P.add_eval _ _)]
    rw [RawModel.one,P.add_step,P.add_zero]
  · next a =>
    have no := (B.bit_output c hc z).resolve_right (mt eq.mp a)
    rw [B.comp_eval (B.pair_eval (rd B z) no), B.run_iff (P.add_eval _ _),P.add_zero]

def countFn : Raw.Func := fun B z =>
  (B.total (.prec .zero A.tick_pr.choose) ⟨trivial,A.tick_pr.choose_spec.1⟩ z).choose

theorem count_pr : Raw.PR A.countFn :=
  ⟨.prec .zero A.tick_pr.choose,⟨trivial,A.tick_pr.choose_spec.1⟩,fun B z =>
    (B.total (.prec .zero A.tick_pr.choose) ⟨trivial,A.tick_pr.choose_spec.1⟩ z).choose_spec⟩

def count (x i : N) := A.countFn R (R.pair x i)

theorem run (x i : N) : R.run (.prec .zero A.tick_pr.choose) (R.pair x i) (A.count R x i) :=
  (R.total (.prec .zero A.tick_pr.choose) ⟨trivial,A.tick_pr.choose_spec.1⟩ (R.pair x i)).choose_spec

theorem init (x : N) : A.count R x R.zero = R.zero :=
  (R.zero_eq _ _).mp ((R.prec_zero _ _ _ _).mp (A.run R x _))

theorem step (x i : N) : A.count R x (R.S i) =
    if A.sees R x i then R.S (A.count R x i) else A.count R x i := by
  symm
  apply (R.run_iff (A.run R x _)).mp
  apply (R.prec_succ _ _ _ _ _).mpr
  refine ⟨_,A.run R x i,?_⟩
  simpa only [tick,R.left_pair,R.right_pair] using
    A.tick_pr.choose_spec.2 R (R.pair x (R.pair i (A.count R x i)))

theorem admitted (x : N) : Fn R.M (A.count R x) := by
  unfold count
  rw [R.p]
  exact (number_fn R A.count_pr).comp ((R.M.K x).pair R.M.idFn)

theorem mono (x : N) : Monotone (A.count R x) := by
  intro i j h
  suffices t : ∀ k, i ≤ k → A.count R x i ≤ A.count R x k from t j h
  apply induction_num R (((R.M.K i).le R.M.idFn).imp ((R.M.K _).le (A.admitted R x)))
  · intro l; rw [le_antisymm l (zero_le R i)]
  intro k ih l
  rcases l.eq_or_lt with e|lt
  · rw [e]
  refine (ih ((lt_next R).mp lt)).trans ?_
  rw [A.step R]
  split
  · exact ((lt_next R).mpr le_rfl).le
  exact le_rfl

theorem strict {x i j : N} (p : A.sees R x i) (l : i < j) :
    A.count R x i < A.count R x j := by
  have e := A.mono R x ((next R).mpr l)
  rw [A.step R,if_pos p] at e
  exact (next R).mp e

theorem choose_index {x n j : N} (h : j < A.count R x n) :
    ∃ i, i < n ∧ A.sees R x i ∧ A.count R x i = j := by
  obtain ⟨y,hy,u⟩ := R.M.least ((R.M.K j).lt (A.admitted R x)) ⟨n,h⟩
  rcases R.cases_num y with z|⟨i,rfl⟩
  · rw [z,A.init R] at hy; exact (not_lt.mpr (zero_le R _) hy).elim
  have lo : A.count R x i ≤ j := le_of_not_gt fun l => lt_irrefl i ((next R).mp (u i l))
  refine ⟨i,(next R).mp (u _ h),?_⟩
  rw [A.step R] at hy
  split at hy
  · next p => exact ⟨p,le_antisymm lo ((lt_next R).mp hy)⟩
  exact (not_lt.mpr lo hy).elim

theorem unique {x i j : N} (p : A.sees R x i) (q : A.sees R x j)
    (e : A.count R x i = A.count R x j) : i = j :=
  le_antisymm (le_of_not_gt fun l => e.symm.not_lt (A.strict R q l))
    (le_of_not_gt fun l => e.not_lt (A.strict R p l))

end Scan
end
end R5WBlocks
