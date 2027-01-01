import R5ZCantorLiftEvenNative
/-! The older packet readers and writers cannot consume the new ordinary
branch. On the weak side the existing writer works for every multiplicity. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 25000
namespace R5Z.Cantor.Queries.LiftRun.Even
open R5ZEvenBT (table trees weakTrees kids blank)
open R5ZStableScanY (evenTree)

theorem oldY (k : ℕ) : R5ZFullRealY.depth (weakTrees k) = 1 := by
  rw [R5ZFullRealY.depth,WellFounded.fix_eq]
  dsimp only [weakTrees]
  rw [WellFounded.fix_eq]
  match k with
  | 0 => rfl
  | 1 => rfl
  | n+2 => rw [List.replicate_succ,List.replicate_succ];rfl

theorem oldB (k : ℕ) : Tower.depth (trees k) = 1 ∧ Self.depth (trees k) = 1 := by
  constructor
  · rw [Tower.depth,WellFounded.fix_eq];dsimp only [trees];rw [WellFounded.fix_eq]
    match k with
    | 0 => rfl
    | 1 => rfl
    | n+2 => rw [kids,List.replicate_succ,List.replicate_succ];rfl
  rw [trees,blank,Self.cons,Self.nil,Nat.max_zero,Self.depth,WellFounded.fix_eq]
  match k with
  | 0 => rfl
  | 1 => rfl
  | n+2 => rw [kids,List.replicate_succ,List.replicate_succ];rfl

theorem weak_write (k : ℕ) : Self.yPort.write (weakTrees k) = some (letter k) := by
  have u : R5ZStableLineY.writeY (weakTrees k) = some (letter k) := by
    change R5ZStableLineY.writeY [R5ZEvenY.root k] = some (4 :: 8 :: List.replicate k 13)
    simpa only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      R5ZEvenY.many [k]
  simp only [Self.yPort,Tower.yPort,oldY,if_pos (by decide : 1 < 2),u];rfl

theorem skip_write (k : ℕ) : Self.bPort.write (trees k) = none := by
  simp only [Self.bPort,Tower.bPort,(oldB k).1,(oldB k).2]
  match k with
  | 0 => rfl
  | 1 => rfl
  | n+2 => simp only [trees,kids,List.replicate_succ];rfl

theorem skip_read (k : ℕ) : Self.bPort.read (R5ZEvenBT.head k) = none := by
  have a : R5ZFullTowerBT.inflateHead (R5ZEvenBT.head k) = none := by
    rw [R5ZFullTowerBT.inflateHead,R5ZEvenBT.decoded,if_pos rfl]
    cases k <;> rfl
  have b : R5ZStableLineBT.read (R5ZEvenBT.head k) = none := by
    rw [R5ZStableLineBT.read,R5ZStableLineBT.headIndex,R5ZEvenBT.decoded,if_pos rfl]
    cases k <;> rfl
  have c : R5ZFullBTPair.read (R5ZEvenBT.head k) = none := by
    rw [R5ZFullBTPair.read,R5ZEvenBT.decoded,if_pos rfl]
    cases k <;> rfl
  have d : R5ZSelfPassBT.inflateHead (R5ZEvenBT.head k) = none := by
    simp only [R5ZSelfPassBT.inflateHead,R5ZEvenBT.decoded,R5ZEvenBT.stable_head]
    cases k with
    | zero => rfl'
    | succ k => rfl
  simp only [Self.bPort,Tower.bPort,Full.bPort,a,b,c,d];rfl
end R5Z.Cantor.Queries.LiftRun.Even
