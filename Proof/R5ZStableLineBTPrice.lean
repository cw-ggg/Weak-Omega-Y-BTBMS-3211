import R5ZStableLineBTNative
import R5ZBTSelect
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZStableLineBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT
open R5ZStableInflate (BTree BPacket RootTop)
open R5ZStableCrownBT
open R5TriProbe (L)

abbrev cost (k : ℕ) : Key := relKey 1 (height 1 k)
abbrev billOf (k : ℕ) := [cost k]

theorem relative (z k : ℕ) : relKey z (height z k) =
    .node (List.replicate k duo ++ [[((true,0),Tree.empty)]]) := by
  simp only [relKey,Tree.map,treeMapCols_eq_map,List.map_append,List.map_replicate,
    List.map_cons,List.map_nil,treeMapCol_eq_map,lt_self_iff_false,ite_false,Nat.sub_self]
  rfl

theorem deg (k : ℕ) : degree (cost k) = k := by
  rw [degree,cost,relative,Tree.cols,List.takeWhile_append_of_pos]
  · simp [duo]
  intro a h;rw [(List.mem_replicate.mp h).2];simp

theorem not_pure (k : ℕ) : cost k ≠ pureFee (degree (cost k)) := by
  rw [deg,cost,relative,pureFee];simp

theorem key (k : ℕ) : HistStart.KeyOK 0 (billOf k) := by
  refine ⟨List.pairwise_singleton _ _, List.Lex.rel (relKey_empty_lt (a:=0) (Forest.empty_lt (ne 1 k))),?_⟩
  intro h m;rw [List.mem_singleton.mp m]
  exact ⟨height 0 k,by rw [cost,relative,relative]⟩

theorem first (k : ℕ) : Public [[],cell k] 1 :=
  .next (by decide : 0 < 1) (R5ZStableInflate.send_at 1 0 [] (by simp) (by simp)
    (height 1 k) [] (.inr (ne 1 k))) .stop

theorem gate (k : ℕ) : pureTop 0 [] (forest [cell k]) = none := by
  rw [cell,R5ZStableInflate.pure_first (List.pairwise_singleton _ _) (ne 1 k)]
  simp [positivePure,show relKey 1 (height 1 k) = cost k from rfl,not_pure]

theorem unmarked_cell (k : ℕ) : mark (priceRow 1 (cell k)) = none := by
  have e : unpaid (priceRow 1 (cell k)) 0 = false := no_fine (key k).2.2
  change (List.find? (unpaid (priceRow 1 (cell k))) [0]) = none
  rw [List.find?_cons,e];rfl

/-- 末件非纯、全早且越过两裸，低接程序返回非强制标志。 -/
theorem low (k : ℕ) : lowGate (priceRow 1 (cell k)) (priceRow 0 []) = some false := by
  have hi := (key k).2.1
  have h : cost k ≠ Tree.empty := (show Tree.empty < cost k from
    relKey_empty_lt (a:=0) (Forest.empty_lt (ne 1 k))).ne'
  change lowGate [(0,cost k)] [] = _
  rw [lowGate,if_neg h]
  change lowDecision [] 0 (billOf k) false = _
  rw [lowDecision,drop_early (key k).2.2 le_rfl]
  change (if cost k = pureFee (degree (cost k)) then none else
    if none = some (billOf k) then some false else
    if two < billOf k then some false else _) = _
  rw [if_neg (not_pure k),if_neg (by simp),if_pos hi]

end R5ZStableLineBT
