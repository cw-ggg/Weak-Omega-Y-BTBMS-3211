import R5ZCantorLiftTowerSeparate
import R5ZSelfReadY
import R5ZSelfWriteY
import R5ZSelfPassBT
import R5ZSelfPacketBT
/-! The two original fixed points, before any conversion of their stable letters. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
namespace R5Z.Cantor.Queries.LiftRun.Self
open R5ZSelfReadY (original w forestY forestB)
open R5ZSelfPassBT (H B₀ T)
open R5ZFullPairRank (Single)
open R5ZTreeBT (tree tree_eq layer)

theorem shapes : R5ZSelfWriteY.forest = forestY ∧ R5ZSelfWriteY.forestB = forestB ∧
    R5ZSelfPacketBT.table = T ∧ R5ZSelfPacketBT.weakTrees = forestY ∧
    R5ZSelfPacketBT.trees = forestB := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem source : Single original w := by
  obtain ⟨_,s,f,t⟩ := R5ZSelfReadY.real
  refine ⟨?_,R5ZSelfReadY.entry,f,t,s⟩
  obtain ⟨x,e,a,_⟩ := R5ZSelfWriteY.original
  let p : OmegaY.Expansion.Dynamics.GeneratedExpr := ⟨x,a.1⟩
  have h : p.val.val = original := e
  rw [Fixed,←h,y_score,←OmegaY.Normalization.generated_rank]
  exact a.2

theorem target : Full.Native B₀ H := by
  refine ⟨?_,R5ZSelfPassBT.blocksB,R5ZSelfPassBT.real,R5ZSelfPassBT.stable_head,?_,
    R5ZSelfPassBT.supportB⟩
  · obtain ⟨x,e⟩ := R5ZSelfPassBT.native
    rw [Fixed,e,b_score]
    exact (R5ZFan.leaf_iff _).mp (by rw [←e];exact ⟨R5ZSelfPassBT.strong,by decide⟩)
  rw [tree_eq R5ZSelfPassBT.supplied.1,layer]
  rfl
end R5Z.Cantor.Queries.LiftRun.Self
