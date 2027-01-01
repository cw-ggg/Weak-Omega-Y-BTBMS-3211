import R5ZCantorLiftDeepPrior
/-! Both older writers fail on the nested high child before the body reader
is enabled. The old weak reader is considered independently. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 22000
namespace R5Z.Cantor.Queries.LiftRun.Deep
open R5ZEvenBody (trees tip skeleton)
open R5ZEvenBT (blank)
open R5ZStableScanY (two YTree)
open R5ZEvenY (childOf host)
open R5ZTipCompress

def body (k : ℕ) := YSide.encode ((Even.input k).map Int.ofNat)
abbrev weakTrees (k : ℕ) := [host [] [childOf (Even.input k)]]

theorem oldB (k : ℕ) : Tower.depth (trees k) = 1 ∧ Self.depth (trees k) = 1 := by
  constructor
  · rw [Tower.depth,WellFounded.fix_eq];dsimp only [trees];rw [WellFounded.fix_eq];rfl
  rw [trees,blank,Self.cons,Self.nil,Nat.max_zero,Self.depth,WellFounded.fix_eq];rfl

theorem oldY (k : ℕ) : R5ZFullRealY.depth (weakTrees k) = 1 ∧ Self.depth (weakTrees k) = 1 := by
  constructor
  · rw [R5ZFullRealY.depth,WellFounded.fix_eq];dsimp only [weakTrees,host];rw [WellFounded.fix_eq];rfl
  rw [weakTrees,host,Self.cons,Self.nil,Nat.max_zero,Self.depth,WellFounded.fix_eq];rfl

theorem skipB (k : ℕ) : Even.bPort.write (trees k) = none := by
  simp only [Even.bPort,Self.bPort,Tower.bPort,(oldB k).1,(oldB k).2]
  rfl

theorem skipY (k : ℕ) : Self.yPort.write (weakTrees k) = none := by
  simp only [Self.yPort,Tower.yPort,(oldY k).1,(oldY k).2]
  rfl
end R5Z.Cantor.Queries.LiftRun.Deep
