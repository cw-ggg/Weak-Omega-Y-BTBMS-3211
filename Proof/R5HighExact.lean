import R5HighExactPoint
import R5HighCheapPos
import R5HighLetters

/-! 统一旧式读取中切实票据的段图。图的域可以为空。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
namespace R5HighExact
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef Function
open R5HighBody R5HighAux.Old R5WPrices R5WGoodPart R5WChart R5HighPrice
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
local infixr:67 " ::: " => Hist.cons

/-- 槽为 y,i,k,x。量化物理位置 t 后，两个子式分别读取 t,i,k,x 和 y,t,x。 -/
def point (K r d : ℕ) : Code K r := someNum (.both
  (reindex (R5HighCheap.source K r d) (0 ::: (fun j => j+2)))
  (reindex (R5HighLetters.letter K r d) (1 ::: 0 ::: (fun j => j+4))))

def exact (K r : ℕ) (j : Fin (K+1)) : Code K r := graph (point K r (K-j.val))

variable {B : Base} {K n r : ℕ} {z : Obj B} {I : Oracle K r B}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] (e : R5HighUp.Entry B.H K n z) {C : Type} [LinearOrder C]
  (trim : Trim e.order (pureZero e.sound e.X.names) C) (b : Letters e.split trim.alpha)
  {Y : Rows B.H} (u : Actual (physicalTable e.sound e.complete e.X.names trim K n) Y)
  (hletter : R5HighLetters.Reads e trim b)
include hletter

theorem point_eval (d : ℕ) (x : Obj B) (k i : Num B.V) (y : Obj B) (v : Env B) :
    (point K r d).eval I (y ::: num B i ::: num B k ::: x ::: v) ↔
      Letter b (partAt u.audit d x k i) y := by
  rw [point,someNum_eval]
  refine Iff.trans ?_ (point_iff u b d x k i y)
  refine exists_congr fun t => (R5HighBody.both_eval _ _).trans (and_congr ?_ ?_)
  · exact Iff.trans (use_eval _ _ (by funext j; cases j <;> rfl))
      (R5HighCheap.source_eval e trim d x k i t v (I:=I))
  exact Iff.trans (use_eval _ _ (by funext j; rcases j with _|_|j <;> rfl))
    (hletter (I:=I) d x t y v)

theorem exact_eval (j : Fin (K+1)) (x : Y.Occ) (g : Obj B) (v : Env B) :
    (exact K r j).eval I (g ::: num B x.val.2 ::: x.val.1 ::: v) ↔
      Exact b (partAt u.audit (K-j.val) x.val.1 x.val.2) g :=
  graph_iff b _ g (fun i y => point_eval e trim b u hletter _ _ _ i y v)

theorem graph_eval (j : Fin (K+1)) (x : Y.Occ) (g : Obj B) (v : Env B) :
    (exact K r j).eval I (g ::: num B x.val.2 ::: x.val.1 ::: v) ↔
      code u.audit b j.succ x = g :=
  (exact_eval e trim b u hletter j x g v).trans (exact_iff u b j x g)

end
end R5HighExact
