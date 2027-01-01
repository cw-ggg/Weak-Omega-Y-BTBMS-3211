import R5ZLiftJointYOrder
import R5ZLiftJointYTree

set_option autoImplicit false
namespace R5ZLiftJointY
open R5Z.Cantor R5Z.Cantor.Queries.LiftRun R5ZHeadWF

theorem renameTree : RenameTree yRun yFace Y R5ZYFirst.Native where
  run _ a _ p := native_on a p

theorem renameRaised : RenameRaised yRun yFace Y where
  stable _ a _ p _ e := (R5ZRaiseSelfY.rename_test a.1 (R5ZReletterY.increasing p) e).2.1
  run x a k p y e b w r := by
    obtain ⟨z,bs,t,_,lo,hi,_,_,u,v,_⟩ := R5ZRaiseSelfY.promote_on a.1 p
    obtain rfl := Option.some.inj (e.symm.trans t)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (r.symm.trans u))
    exact ⟨_,v,lo,hi⟩

end R5ZLiftJointY
