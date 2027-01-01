import R5ZCantorLiftInstance
import R5ZLiftStableTransfer
import R5ZLiftAcrossOrder
/-! No extra hypothesis on the promotion step. The only free functions are
    the two terminal resolvers. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (yFace bFace wellY wellB)
open Heads (Forward Backward)
open Weak (Word)
open BTBMS (Forest)

theorem bridgeY : Bridge yRun bRun yFace bFace Y B R5ZYFirst.Native R5ZSupportBT.Supplied where
  left := rulesY
  right := rulesB
  empty := Site.weak_empty
  inputs := inputsY
  natural _ _ p q i j _ _ c d t := by
    have z := R5ZLiftNatural.main sideY.model sideB.model p q i j c d t wellY wellB
    exact ⟨z.1,z.2.2⟩
  pass _ _ _ a h :=
    ⟨a,R5ZLiftAcrossOrder.across a R5ZLiftJointY.renameTree R5ZLiftJointBT.renameTree,
      fun _ _ p _ _ e => StableTransfer.target_calls a p e,
      fun _ _ p _ _ e => StableTransfer.stableY a p e h⟩

theorem bridgeB : Bridge bRun yRun bFace yFace B Y R5ZSupportBT.Supplied R5ZYFirst.Native where
  left := rulesB
  right := rulesY
  empty := Site.ordinary_empty
  inputs := inputsB
  natural _ _ p q i j _ _ c d t := by
    have z := R5ZLiftNatural.main sideB.model sideY.model p q i j c d t wellB wellY
    exact ⟨z.1,z.2.2⟩
  pass _ _ _ a h :=
    ⟨a,R5ZLiftAcrossOrder.across a R5ZLiftJointBT.renameTree R5ZLiftJointY.renameTree,
      fun _ _ p _ _ e => StableTransfer.target_calls a p e,
      fun _ _ p _ _ e => StableTransfer.stableB a p e h⟩

abbrev StablePair (r : Forward) (s : Backward) := Terminals yRun bRun yFace bFace r s

variable {r : Forward} {s : Backward}

theorem laws (h : StablePair r s) : Heads.Laws (toB r) (toY s) := by
  obtain ⟨c,k,t,_⟩ := h.global bridgeY bridgeB
  exact ⟨c,k,t⟩

theorem all_levels (h : StablePair r s) (n : ℕ) :
    Prior yRun bRun yFace bFace n (toB r) (toY s) ∧
    Prior bRun yRun bFace yFace n (toY s) (toB r) := h.all bridgeY bridgeB n

theorem native (h : StablePair r s) (x : Word) (y : Forest) :
    (Heads.fromY (toB r) x = some y ↔ R5Translator.EqualRank x y) ∧
    (Heads.fromBT (toB r) (toY s) y = some x ↔ R5Translator.EqualRank x y) :=
  ⟨(laws h).graphY _ _,(laws h).graphBT _ _⟩
end R5Z.Cantor.Queries.LiftRun
