import R5HighBillsLedger
import R5HighChoiceJoin

/-! 在任何时刻，旧贪心轨迹命中均蕴含成员式，完全不依赖比较式的正确性。 -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 11000
namespace R5HighBills
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef Function
open R5HighBody R5HighAux.Old R5HighUp R5HighEvents R5HighRoot
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
local infixr:67 " ::: " => Hist.cons
variable {B : Base} {K n r : ℕ} {v : Env B} {I : Oracle K r B} {x : Obj B}

theorem bad_mem (c : Search K r) (h : c.bad.eval I (x ::: v)) : c.member.eval I (x ::: v) := by
  simp only [Search.bad,ex_eval,R5HighBody.both_eval,someNum_eval,allNum_eval,allObj_eval,
    implies_eval,Search.atCell_eval] at h
  obtain ⟨g,_,⟨k,_,w⟩,p,_⟩ := h
  exact (use_eval _ _ (by funext j; cases j <;> rfl)).mp (p k x w)

theorem hit_mem (P : R5HighCuts.Inputs B.H) (c : Search K r) (h : c.hit.eval I (x ::: v)) :
    c.member.eval I (x ::: v) := by
  rw [Search.hit,someNum_eval] at h
  obtain ⟨k,h⟩ := h
  simp only [Search.reach,ex_eval,R5HighBody.both_eval,Search.atCell_eval] at h
  obtain ⟨g,q,a⟩ := h
  have trail : c.trail.eval I (g ::: v) := (use_eval _ _ (by funext j; cases j <;> rfl)).mp q
  simp only [Search.trail,allNum_eval,allObj_eval,implies_eval,R5HighBody.entry_eval,
    R5HighBody.both_eval] at trail
  have step := trail k x a
  apply bad_mem c
  letI := numOrder B.H
  rcases P.h.pred k with rfl|⟨j,rfl⟩
  · have b := step.1 ((Search.first_eval P 1 rfl).mpr rfl)
    have u : c.best.eval I (x ::: v) := (use_eval _ _ (by funext i; cases i <;> rfl)).mp b
    exact u.1
  have b := step.2 j ((Search.after_eval P 0 2 rfl rfl).mpr rfl)
  simp only [ex_eval,R5HighBody.both_eval] at b
  obtain ⟨y,_,b⟩ := b
  have u : c.step.eval I (y ::: x ::: v) := (use_eval _ _ (by funext i; rcases i with _|_|i <;> rfl)).mp b
  rw [Search.step,R5HighBody.both_eval,Search.under,R5HighBody.both_eval] at u
  exact (use_eval _ _ (by funext i; cases i <;> rfl)).mp u.1.1

/- 不预设后切的命中或价表语义。从实选位剥去分派，取实际命中的标签。 -/
theorem chosen_selected (A : Atoms K r) {t : Time K B} {z : Obj B}
    (h : A.body.eval I (inputs (digits B t) (chosen B x) z)) :
    A.selected.eval I (x ::: R5HighBody.base t z) := by
  simp only [Atoms.body,R5HighBody.both_eval,alt_eval,someOrd_eval,ex_eval,Atoms.branch_eval] at h
  rcases h.2 with ⟨a,b,_⟩|⟨y,b,c⟩
  · exact (disjoint a x b).elim
  exact (chosen_inj B b : y = x) ▸ c

open R5HighUp.Selection

theorem selected_mem (P : R5HighCuts.Inputs B.H) (p : Programs K n) (i : Fin (n+6))
    (a : i.val ≠ 0) {J : Oracle K (i.val+1) B}
    (h : (p.plan.rows i a).selected.eval J (x ::: v)) :
    ∃ u, (p.search i).member.eval J (x ::: label B u ::: v) := by
  rw [Atoms.selected,alt_eval] at h
  rcases h with h|h
  · change (select (p.search i) (p.search i).hit).eval J (x ::: v) at h
    rw [Selection.select,someLabel_eval] at h
    obtain ⟨u,g⟩ := h
    rw [R5HighBody.both_eval] at g
    refine ⟨u,hit_mem P _ ?_⟩
    exact (use_eval _ _ (by funext j; rcases j with _|_|j <;> rfl)).mp g.2
  rw [someOrd_eval] at h
  obtain ⟨u,g⟩ := h
  rw [R5HighBody.both_eval] at g
  have b : (positive (p.search i)).hit.eval J (x ::: ordObj B u ::: v) :=
    (use_eval _ _ (by funext j; rcases j with _|_|j <;> rfl)).mp g.2
  have m := hit_mem P _ b
  refine ⟨↑u,?_⟩
  exact (upName_eval _ 1 u rfl (by funext j; rcases j with _|_|j <;> rfl)).mp m

variable {S : Obj B → Oracle K (n+6) B} {z : Obj B}
  {cost : Active.Registry K n} {point : Tables K (n+6)}

open R5HighChoice (full)

theorem to_first (P : R5HighCuts.Inputs B.H)
    (sol : Solves (full cost point).plan.bodies.tables z (S z))
    (i : Fin (n+6)) (a : i.val ≠ 0) (t : Time K B) (h : S z i t (chosen B x)) :
    S z 0 (bottom K B) (chosen B x) := by
  let p := full cost point
  rw [sol,Plan.bodies,atRow _ _ i a] at h
  obtain ⟨u,m⟩ := selected_mem P p i a (chosen_selected _ h)
  let act := Active.stages (Active.register cost)
  change (R5HighActive.member act point i).eval (earlier (S z) i t)
    (x ::: label B u ::: R5HighBody.base t z) at m
  rw [R5HighActive.member,if_neg a,R5HighBody.both_eval] at m
  have q : (everyPrior i act true).eval (earlier (S z) i t) (x ::: R5HighBody.base t z) :=
    (use_eval _ _ (by funext j; cases j <;> rfl)).mp m.1
  rw [everyPrior_eval] at q
  apply q 0 (bottom K B) (fun l => (a (congrArg Fin.val l.symm)).elim)
  rw [show R5HighAux.index i 0 = 0 from rfl]
  rw [show act = Active.stages (Active.register cost) from rfl,Active.stages,alt_eval]
  left
  rw [Active.gate_eval]
  exact ⟨Or.inl rfl,Active.bottom_eval.mpr rfl⟩

local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] (e : Entry B.H K n z) (normal : R5HighChoice.Normal (B:=B) e)
  (hp : ∀ x j, (point 0).eval (R5HighRoot.Syntax.empty K B)
    (num B j ::: x ::: R5HighBody.base (bottom K B) z) ↔ e.X.cut x = j)
include normal hp

theorem back (sol : Solves (full cost point).plan.bodies.tables z (S z)) :
    ∀ x, R5HighPrice.selected S z x → (e.X.slice e.key).selected x := by
  intro x m
  exact (R5HighChoice.full_selected (T:=S) normal sol hp x).mp
    (to_first e.X.inputs sol 2 (by simp [Nat.mod_eq_of_lt (show 2 < n+6 by omega)]) (bottom K B) m)

theorem agrees (cost : Active.Registry K n) :
    (positive ((full cost point).search 0)).Agrees e.X e.key z := by
  let act := Active.stages (Active.register cost)
  have u : Uniform ((full cost point).search 0) (R5HighRoot.Syntax.empty K B)
      (R5HighBody.base (bottom K B) z) e.X.inputs (e.X.raw e.key) :=
    R5HighChoice.uniform (m:=R5HighActive.member act point 0) (l:=R5HighLevels.less point 0)
      normal (fun a x => R5HighActive.stock_eval e _ a x)
      (fun _ x y => R5HighLevels.row_eval e hp _ x y)
  exact positive_eval u

end
end R5HighBills
