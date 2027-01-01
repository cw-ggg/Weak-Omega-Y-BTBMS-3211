import R5ZFrontBTWindowSupply
import R5ZFrontBTWindowSource
import R5ZCantorLiftSelfPort

/-! 已实现的合并端口。末支成功必须反查最高口，前三支使用各自的精确像。 -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 10000
namespace R5ZFrontFresh
open BTBMS R5Z.PhysBT R5Z.HistRun R5Z.Cantor.Queries.LiftRun
open R5ZFrontBTWindow (gate gate_window window_iff supplied_window)
open R5ZFrontBTGate (Provisional Window)
open R5ZStableBT (decodeHead)
open R5ZSelfPassBT (deflateHead head_out pushTop checked_spec)
open R5ZStableInflate (BTree)
variable {H E J : Forest} {ts : List BTree}

theorem push_gate (h : pushTop E = some J) : pureTop 0 [] (forest E.cols.tail) ≠ none := by
  intro no
  unfold pushTop at h
  split at h
  · rename_i a e
    rw [e,List.tail_cons] at no
    simp [no] at h
  contradiction

theorem concrete_gate (w : deflateHead J = some H) : gate H ≠ none := by
  have h := R5ZSelfPassBT.inverse.mpr (head_out.mp w).2.2
  obtain ⟨_,e,_⟩ := Option.bind_eq_some_iff.mp h
  exact push_gate (checked_spec.mp e).1

theorem old_supply (w : Tower.bPort.write ts = some H) : R5ZSupportBT.Supplied H := by
  let v := (R5ZFullTowerPacket.writeBT (Tower.depth ts) ts).bind R5ZFullTowerBT.deflateHead
  change (v <|> Full.bPort.write ts) = _ at w
  cases h : v with
  | some d =>
    rw [h] at w
    obtain rfl := Option.some.inj w
    obtain ⟨_,_,y⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,rfl,_⟩ := R5ZFullTowerBT.head_range.mp (R5ZFullTowerBT.inverse_head.mpr y)
    exact R5ZFullPairRank.supplied _ _
  | none =>
    rw [h] at w
    change (R5ZStableLineBT.write ts <|> R5ZFullBTPair.write ts) = some H at w
    cases g : R5ZStableLineBT.write ts with
    | some d =>
      rw [g] at w
      obtain rfl := Option.some.inj w
      obtain ⟨k,rfl,_⟩ := R5ZStableLineBT.write_range.mp g
      exact (R5ZStableLineBT.real _).1
    | none =>
      rw [g] at w
      exact (R5ZFullBTPair.inverse.mpr (R5ZFullBTPair.write_spec.mp w)).1.1

theorem port_cases (w : Self.bPort.write ts = some H) : R5ZSupportBT.Supplied H ∨ gate H ≠ none := by
  change (Tower.bPort.write ts <|> (R5ZSelfPacketBT.writeBT (Self.depth ts) ts).bind deflateHead) = _ at w
  cases e : Tower.bPort.write ts with
  | some d =>
    rw [e] at w
    obtain rfl := Option.some.inj w
    exact .inl (old_supply e)
  | none =>
    rw [e] at w
    change (R5ZSelfPacketBT.writeBT (Self.depth ts) ts).bind deflateHead = some H at w
    obtain ⟨_,_,u⟩ := Option.bind_eq_some_iff.mp w
    exact .inr (concrete_gate u)

theorem port_window (p : Provisional H) (w : Self.bPort.write ts = some H) : Window H := by
  rcases port_cases w with r|r
  · exact supplied_window p.toShape r (List.take_prefix _ _)
  exact gate_window p r

end R5ZFrontFresh
