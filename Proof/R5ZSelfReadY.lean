import R5ZSelfReadYNative
import R5ZSelfReadYTree
import R5ZSelfReadYTrace
import R5ZSelfReadYEntry
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000
namespace R5ZSelfReadY
open R5Z R5Z.Fee R5ZStableScanY R5ZZoneYRun R5ZTipStruct
open BTBMS (Forest)

theorem actual : read w = some forestY := by
  rw [read,events];rfl

theorem roundtrip (r : Y → Option Forest) (q : Forest → Option Y) :
    LetterRun.entry original = [w] ∧ R5ZHeadWF.yFace.Fin w ∧ R5ZStableY.stable w = true ∧ read w = some forestY ∧
    (read w).bind (resolveTrees yCodec bCodec (go r) w 11) = some ([],forestB) ∧
    ∀ h, resolveTrees bCodec yCodec (back q) h 11 forestB = some ([],forestY) := by
  obtain ⟨f,g,_⟩ := swap r q
  exact ⟨entry,real.2.2.1,real.2.2.2,actual,by rw [actual];exact f,g⟩
end R5ZSelfReadY
