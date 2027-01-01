import R5ZSelfReadYRows
import R5ZSelfReadYRules
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
namespace R5ZSelfReadY
open R5Z R5Z.Fee R5ZStableScanY R5ZZoneYRun
open R5ZFullReadY (atCol headRows lastRows highest)
open R5ZYLiftPosition (stem extra)

/-- 第 5 列跳过最后的名 4，后继的实际链也不再有 4。 -/
theorem paths : chain (fullHead w) ledger = true ∧
    names headRows [2] = some [2] ∧ names (lastRows true) [2,3] = some [2,3] ∧
    names five [2,3,4] = some [2,3] ∧ names six [2,3,5] = some [2,3,5] := by decide +kernel

theorem zones : zone ledger 3 = some ⟨true,1,none,4⟩ ∧
    zone ledger 4 = some ⟨false,1,none,5⟩ ∧ zone ledger 5 = some ⟨false,0,none,6⟩ ∧
    zone ledger 6 = some ⟨false,0,none,7⟩ := ⟨rfl,rfl,rfl,rfl⟩

theorem linked_at : links 3 ⟨true,1,none,4⟩ headRows (lastRows true) = some (true,3,4) ∧
    links 4 ⟨false,1,none,5⟩ (lastRows true) five = none ∧
    turn five (stem 3) 3 1 = none ∧ mark five = none ∧ mark six = none ∧
    reserve ledger 3 (extra 2) 2 = some [(2,0,0)] ∧ reserve ledger 4 (extra 3) 3 = some [] := by
  rw [no_turn];decide +kernel

theorem span (i : ℕ) (a : 4 ≤ i) (t : i ≤ 6) : cover ledger i (stem 3) = some (4,extra 3,3) := by
  apply latest (by decide) a rfl
  intro k h v
  rcases (show k = 5 ∨ k = 6 by omega) with rfl|rfl <;> rfl

theorem carries : issued (lastRows true) (stem 3) = some (extra 3,3) ∧
    issued five (stem 3) = none ∧ issued six (stem 3) = none ∧
    cover ledger 4 (stem 3) = some (4,extra 3,3) ∧
    cover ledger 5 (stem 3) = some (4,extra 3,3) ∧
    cover ledger 6 (stem 3) = some (4,extra 3,3) ∧
    cover ledger 6 h3 = some (4,extra 2,3) ∧ cover ledger 6 h5 = some (6,extra 2,5) := by
  exact ⟨rfl,rfl,rfl,span 4 le_rfl (by decide),span 5 (by decide) (by decide),
    span 6 (by decide) le_rfl,rfl,rfl⟩

theorem price : fee ledger 4 false [2,3] (stem 3) = some (0,1) ∧
    fee ledger 5 true [2,3] (stem 3) = some (0,1) ∧
    fee ledger 6 false [2,3,5] (stem 3) = some (0,1) ∧
    fee ledger 6 true [2,3,5] (stem 5) = some (0,0) := by
  obtain ⟨_,_,_,c4,c5,c6,_⟩ := carries
  have z := zones.2.1
  exact ⟨carried c4 (by decide) z rfl rfl (.inl rfl),
    carried c5 (by decide) z rfl rfl (.inr (.inr rfl)),
    carried c6 (by decide) z rfl rfl (.inr (.inl rfl)),rfl⟩

theorem amounts : amount ledger 3 [2] = some [(2,1,0)] ∧
    amount ledger 4 [2,3] = some [] ∧ amount ledger 5 [2,3] = some [] ∧
    amount ledger 6 [2,3,5] = some [] := by decide +kernel

theorem raw : receive ledger 3 2 [2] = some [(2,highest 0),(2,1,0)] ∧
    receive ledger 4 2 [2,3] = some [(3,highest 0),(3,highest 1),(3,1,0),(3,0,1)] ∧
    receive ledger 5 2 [2,3] = some [(3,highest 0),(3,highest 1),(3,1,0),(3,0,1)] ∧
    receive ledger 6 2 [2,3,5] = some [(5,highest 0),(5,highest 1),(5,highest 2),
      (5,1,0),(5,0,1),(5,0,0)] := by decide +kernel

theorem paid : charges ledger 3 [2] = some [(0,up (1,0))] ∧
    charges ledger 4 [2,3] = some [(1,up (1,0)),(1,up (0,1))] ∧
    charges ledger 5 [2,3] = some [(1,up (1,0)),(1,up (0,1))] ∧
    charges ledger 6 [2,3,5] = some [(2,up (1,0)),(2,up (0,1)),(2,empty)] :=
  ⟨rfl,rfl,rfl,rfl⟩
end R5ZSelfReadY
