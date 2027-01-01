import R5ZFullWriteYTransfer
import R5ZFullWriteYFamily
import R5ZFullReadY
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000
namespace R5ZFullWriteY
open R5Z R5ZStableScanY R5ZTipStruct
open R5ZFullReadY (forestY forestB)
open R5ZYLiftPosition (b)
variable {n : ℕ}

/-- 逐行程序在前四个非平凡复制次数上独立检查最高记录。 -/
theorem rows_small (h : 2 ≤ n) (k : n ≤ 5) :
    render (forestY n) = some ((List.range n).map own) := by
  rcases (show n=2 ∨ n=3 ∨ n=4 ∨ n=5 by omega) with rfl|rfl|rfl|rfl <;> decide +kernel

theorem agree_small (h : 2 ≤ n) (k : n ≤ 5) :
    writeY (forestY n) = Reduced.write n (forestY n) := by
  rw [writeY,rows_small h k,Reduced.write]
  have e : Reduced.run n 0 (forestY n) = some ((List.range n).map own) := by
    rw [forestY,trace _ _ _ (by omega),List.range_eq_range']
  rw [e]

/-- 稳定头真实读树，两次实际换树，再写回头和原字。没有普通头反读的前提。 -/
theorem two_passes (h : 2 ≤ n) : ∃ w, LetterRun.entry (b n) = [w] ∧
    R5ZHeadWF.yFace.Fin w ∧ R5ZStableY.stable w = true ∧
    (∀ r, (R5ZFullReadY.read w).bind (resolveTrees yCodec bCodec (go r) w (2*n+3)) =
      some ([],forestB n)) ∧
    (∀ q d, (resolveTrees bCodec yCodec (back q) d (2*n+3) (forestB n)).bind
      (fun a => Reduced.write n a.2) = some w) ∧
    (n ≤ 5 → (R5ZFullReadY.read w).bind writeY = some w) ∧
    YRestore.restoreY [w] = b n := by
  obtain ⟨w,p,_,f,s,_,a,v,t⟩ := R5ZFullReadY.roundtrip h
  have b' := write_family (by omega) p
  refine ⟨w,p,f,s,v,fun q d => ?_,fun l => ?_,?_⟩
  · rw [t q d,Option.bind_some];exact b'
  · rw [a,Option.bind_some,agree_small h l];exact b'
  rw [← p];exact YRestore.readback (R5ZYLiftPosition.epsilon (n:=n) (by omega))
end R5ZFullWriteY
