import R5HighRootSearch

/-! 对旧部贪心序列定义逐步极小性和内部有限的逆向证书。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5HighRoot
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5HighAux.Old R5HighBody R5HighCuts R5WDescent R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K r : ℕ} {J : Oracle K r B} {v : Env B}
  {L S : Type} [LinearOrder L]
local infixr:67 " ::: " => Hist.cons

namespace Search
variable (c : Search K r) {P : Inputs B.H} {F : Fibre B.H L S} {a : Label B.H}

def best : Code K r := .both c.bad (allObj (implies (Atoms.skip c.bad)
  (reindex c.priority (1 ::: 0 ::: (fun i => i+2)))))

def under : Code K r := .both (reindex c.bad (1 ::: (fun i => i+2)))
  (reindex c.less (1 ::: 0 ::: (fun i => i+2)))

def step : Code K r := .both c.under (allObj (implies
  (reindex c.under (1 ::: 0 ::: (fun i => i+3))) (reindex c.priority (2 ::: 0 ::: (fun i => i+3)))))

/-- 槽顺序为 x,j,y,i,g。 -/
def trail : Code K r := allNum (allObj (implies R5HighBody.entry (.both
  (implies (first 1) (reindex c.best (0 ::: (fun i => i+3))))
  (allNum (implies (after 0 2) (.ex (.both (atCell 4 1 0)
    (reindex c.step (0 ::: 2 ::: (fun i => i+5))))))))))

def reach : Code K r := .ex (.both (reindex c.trail (0 ::: (fun i => i+3))) (atCell 0 1 2))

def hit : Code K r := someNum c.reach

variable {c} (h : c.Valid J v P F a)
include h

theorem best_eval (y : Obj B) :
    letI := numOrder B.H
    letI := numBot (H:=B.H) P.h
    c.best.eval J (y ::: v) ↔ (greedy P.D P.p F a).root y := by
  simp only [best,R5HighBody.both_eval,allObj_eval,implies_eval,Atoms.skip_eval,bad_eval h]
  refine and_congr Iff.rfl (forall_congr' fun z => imp_congr Iff.rfl (Iff.trans ?_ (h.priority y z)))
  exact use_eval _ _ (by funext t;rcases t with _|_|t <;> rfl)

theorem under_eval (x y : Obj B) :
    letI := numOrder B.H
    letI := numBot (H:=B.H) P.h
    c.under.eval J (x ::: y ::: v) ↔ BelowBad P.D F a x y := by
  rw [under,R5HighBody.both_eval]
  refine and_congr (Iff.trans ?_ (bad_eval h y)) (Iff.trans ?_ (h.less y x))
  · exact use_eval _ _ (by funext t;cases t <;> rfl)
  exact use_eval _ _ (by funext t;rcases t with _|_|t <;> rfl)

theorem step_eval (x y : Obj B) :
    letI := numOrder B.H
    letI := numBot (H:=B.H) P.h
    c.step.eval J (x ::: y ::: v) ↔ (greedy P.D P.p F a).step x y := by
  simp only [step,R5HighBody.both_eval,allObj_eval,implies_eval,under_eval h]
  refine and_congr Iff.rfl (forall_congr' fun z => imp_congr (Iff.trans ?_ (under_eval h x z))
    (Iff.trans ?_ (h.priority y z)))
  all_goals exact use_eval _ _ (by funext t;rcases t with _|_|t <;> rfl)

theorem trail_eval (g : Obj B) :
    letI := numOrder B.H
    letI := numBot (H:=B.H) P.h
    c.trail.eval J (g ::: v) ↔ (greedy P.D P.p F a).Trail B.H P.A g := by
  simp only [trail,allNum_eval,allObj_eval,implies_eval,entry_eval,R5HighBody.both_eval,
    ex_eval,atCell_eval]
  refine forall_congr' fun i => forall_congr' fun y => imp_congr Iff.rfl
    (and_congr (imp_congr (first_eval P 1 rfl) (Iff.trans ?_ (best_eval h y))) ?_)
  · exact use_eval _ _ (by funext t; cases t <;> rfl)
  refine forall_congr' fun j => imp_congr (after_eval P 0 2 rfl rfl)
    (exists_congr fun x => and_congr Iff.rfl (Iff.trans ?_ (step_eval h x y)))
  exact use_eval _ _ (by funext t;rcases t with _|_|t <;> rfl)

theorem reach_eval (n : Num B.V) (y : Obj B) :
    letI := numOrder B.H
    letI := numBot (H:=B.H) P.h
    c.reach.eval J (num B n ::: y ::: v) ↔ (greedy P.D P.p F a).Reach B.H P.A n y := by
  simp only [reach,ex_eval,R5HighBody.both_eval,atCell_eval]
  refine exists_congr fun g => and_congr (Iff.trans ?_ (trail_eval h g)) Iff.rfl
  exact use_eval _ _ (by funext t;cases t <;> rfl)

theorem hit_eval (y : Obj B) : c.hit.eval J (y ::: v) ↔ P.hit F a y := by
  rw [hit,someNum_eval]
  exact exists_congr fun n => reach_eval h n y

omit h in
theorem root_hits {d : Num B.V → Num B.V} [LinearOrder (Num B.V)] [Zero (Num B.V)]
    {R : RawModel (Tests B.V)} {m : ℕ} {D : R5WCode.Decoder m} {A : Raw (Tests B.V)}
    (Y : Request R B.H D d A) (k : R5WFreeze.Keys B.V L) (p : Search K 1) (z : Obj B)
    (q : ∀ u, p.Valid (Syntax.empty K B)
      (ordObj B u ::: R5HighBody.base (bottom K B) z) Y.inputs (Y.raw k) ↑u) :
    Hits Y k (reindex p.hit (1 ::: 0 ::: (fun i => i+2))) z := by
  intro u x
  refine Iff.trans ?_ (hit_eval (q u) x)
  exact use_eval _ _ (by funext t;rcases t with _|_|t <;> rfl)
end Search
end
end R5HighRoot
