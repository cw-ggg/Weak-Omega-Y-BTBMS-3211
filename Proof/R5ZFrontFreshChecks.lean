import R5ZFrontFresh
import R5ZFrontBTWindowEdge

/-! 实写、非平价包、边界排除。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZFrontFresh
open BTBMS R5Z.PhysBT R5Z.Cantor.Queries.LiftRun
open R5ZStableBT (decodeHead)
open R5ZStableProtectBT (Deflate)
open R5ZFrontBTWindow (edge counterexample edge_returns edge_three height)
open R5ZSelfPacketBT (writeBT)
open R5ZStableInflate (BTree)

theorem actual_example : R5ZFrontBTWindow.test R5ZSelfPassBT.H = true :=
  actual (n:=4) (ts:=R5ZSelfReadY.forestB) (J:=R5ZSelfPassBT.T) (R5ZSelfPacketBT.write_trees le_rfl)
    ((R5ZSelfPassBT.physical.2.1 _).mpr rfl)

theorem exclude_edge (n : ℕ) (ts : List BTree) (J : Forest) (w : writeBT n ts = some J) :
    ¬ Deflate J (decodeHead edge) := by
  intro d
  exact edge_three.2 ((R5ZFrontBTWindow.window_iff edge_returns.1.toShape).mpr (actual w d))

theorem exclude_port (ts : List BTree) : Self.bPort.write ts ≠ some edge :=
  fun w => edge_three.2 (port_window edge_returns.1 w)

theorem arbitrary_child (n : ℕ) (H : Forest) (T : Stack) :
    forest (List.replicate n (R5ZRaisedBT.twice 1) ++
      [(0,H)].foldl R5ZFullTowerPacket.push (R5ZSelfPacketBT.seed 1 0)::T) < height 1 (n+1) :=
  path_child (path:=[0]) (k:=0) (by simp) rfl (by simp) T n

theorem bad_value (n z p : ℕ) (F : Forest) (a : Column) (R : Stack) :
    ¬ Capped z (valueFee z n (((p,F)::a)::R)) := by rw [value_iff];simp

end R5ZFrontFresh
