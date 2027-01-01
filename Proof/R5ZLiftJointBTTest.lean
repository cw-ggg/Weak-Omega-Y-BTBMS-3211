import R5ZLiftJointBT

/-! 直接展开两条接口，检查实头、覆盖词和任意供应字母三个入口。 -/
set_option autoImplicit false
namespace R5ZLiftJointBT.Test
open BTBMS (Forest)
open R5Z.Cantor (B Named Codec)
open R5Z.Cantor.Queries (On)
open R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (bFace)
open R5ZSupportBT (Supplied)
open R5ZZoneBTRun (supportLeaves rename RealHead)
open R5ZTreeBT (tree)
variable {x y : Forest} {b c : BBook} {w v : List Forest}

theorem order (a : RealHead x) (d : RealHead y) (r : bRun.raise x = some (b,w))
    (s : bRun.raise y = some (c,v)) : x < y ↔ JointLT bFace b w c v :=
  imageOrder.compare _ _ a d _ _ _ _ r s

theorem image (u : CoverB c v) : LandsB c v ↔
    ∀ h ∈ c.high, ∃ b w, bRun.raise h = some (b,w) ∧ JointLT bFace b w c v :=
  imageOrder.image c v u

theorem letter (a : Supplied x) (g : Forest → Option Forest) (h : On B B g (supportLeaves x)) :
    ∃ y, rename g x = some y ∧ Supplied y ∧
      Named.mapAt (rename g) (Codec.forests.rename g) (BTBMS.Scan.mu x) (tree x) = some (tree y) :=
  renameTree.run x a g h
end R5ZLiftJointBT.Test
