import R5HighBlank
import R5HighLevelsKey
import R5HighBillsRelation

/-! 任意旧对象的纯空前段和有效位置。在中切位外另行判定。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5HighBills
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef Function OneY.PairPTO.ACA
open R5HighBody R5HighAux.Old R5HighLevels R5WFreeze R5WKeys R5WInternal R5WPool R5WBranches
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
local infixr:67 " ::: " => Hist.cons
theorem inside : Read R5HighBlank.layout (fun m t => t.1 < lengthAt m.R m.B.H t.2.1) :=
  (Calc.var ⟨0,fun _ _ => rfl⟩).lt (lengths ⟨1,fun _ _ => rfl⟩)

variable {K r n : ℕ} {B : Base} {I : Oracle K r B} {v' : Env B} {z : Obj B}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] (e : R5HighUp.Entry B.H K n z)

def blank : Code K r := (R5HighBlank.lookup K r).choose

def inRow : Code K r := (inside K r).choose

theorem blank_eval (x : Obj B) (k : Num B.V) :
    blank.eval I (num B k ::: x ::: v') ↔ k < clear e.R e.X.names x :=
  (R5HighBlank.lookup K r).choose_spec ⟨B,K,n,z,e⟩ I (k,x,v')

theorem inRow_eval (x : Obj B) (k : Num B.V) :
    inRow.eval I (num B k ::: x ::: v') ↔ k < lengthAt e.R B.H x :=
  (inside K r).choose_spec ⟨B,K,n,z,e⟩ I (k,x,v')

end
end R5HighBills
