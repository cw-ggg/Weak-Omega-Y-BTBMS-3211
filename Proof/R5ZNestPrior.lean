import R5ZNestPriorRead
import R5ZCantorLiftEvenFamily
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace R5ZNestPrior
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZNestGrid (head single)
open R5ZZoneYRun (fullHead)
open R5ZSelfTerm (letter_none atom_none unread)
open R5ZHeadWF (yFace bFace)
open R5ZFullPairRank (Single)

theorem earlier (n : ℕ) : Even.weakMachine.read (head n) = none := by
  have h : R5ZFullReadY.read (head n) = none ∧ R5ZSelfReadY.read (head n) = none := by
    match n with
    | 0 => exact short 0 (by decide)
    | 1 => exact short 1 (by decide)
    | k+2 => exact long k
  change (Even.yPort R5ZEvenFamily.readMany).read (head n) = none
  simp only [Even.yPort,Self.yPort,Tower.yPort,Full.yPort,scan,h.1,h.2,many];rfl

/-- 单字母原词的根字母读不出时，整词也读不出。 -/
theorem missingY {x d : Weak.Word} {g : Heads.Forward} (h : Single x d) (e : g d = none) :
    Heads.fromY g x = none := by
  have dense : yFace.dense d = some d := by
    apply Heads.weak_model.law.identity _ h.fin.1
    change ∀ t ∈ weak.support d, _
    rw [h.support];simp
  have u : Heads.letterY g d [] = none :=
    letter_none (A:=Site.ySite) (D:=Site.bSite) (G:=bFace) h.tree dense e []
  unfold Heads.fromY checkY
  split
  · exact atom_none Codec.words_ok weak_step h.fixed h.blocks h.support u _
  rfl

theorem missed (n m : ℕ) : Even.toBT m (fullHead (head n)) = none :=
  missingY (g:=R5ZTipDepth.run yRun bRun Even.weakMachine m) (single n)
    (unread (P:=Even.weakMachine) (single n).stable (earlier n) m)
end R5ZNestPrior
