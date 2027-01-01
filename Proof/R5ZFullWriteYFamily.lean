import R5ZFullWriteYSpine
import R5ZFullReadYFamily
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace R5ZFullWriteY
open R5Z
open R5ZStableScanY (Y up)
open R5ZFullReadY (tower forestY batchFee tower_succ)
open R5ZYLiftPosition (b)
open Reduced
variable {k j n : ℕ} {w : Y}

theorem trace (k j n : ℕ) (e : j+k = n) :
    run k j (tower [] ([1] : Y) n k j) = some ((List.range' j k).map own) := by
  induction k generalizing j with
  | zero => rw [show tower [] ([1] : Y) n 0 j = [] by rfl];rfl
  | succ k ih =>
    rw [List.range'_succ,List.map_cons,tower_succ,batchFee]
    cases k with
    | zero =>
      rw [if_neg (by omega : ¬j+1 < n)]
      exact Reduced.last j
    | succ k =>
      rw [if_pos (by omega : j+1 < n)]
      let hs := tower [] ([1] : Y) n (k+1) (j+1)
      have h : hs ≠ [] := by rw [show hs = _ from tower_succ _ _ _ _ _];simp
      change run (k+1+1) j (headAt j (up (1,0)) hs) = _
      rw [Reduced.step (k+1) j hs h,show run (k+1) (j+1) hs = _ from ih (j+1) (by omega)]
      rfl

theorem write_family (hn : 1 ≤ n) (h : LetterRun.entry (b n) = [w]) :
    Reduced.write n (forestY n) = some w := by
  rw [Reduced.write,forestY,trace _ _ _ (by omega),←List.range_eq_range',Option.bind_eq_bind,Option.bind_some]
  have a := decoded hn h
  cases e : fill ((List.range n).map own) <;> rw [e] at a <;> exact a

/-- 从弱原字到真实稳定头，再经读取、压缩分配、补格、解码和回冠。 -/
theorem round_family (hn : 2 ≤ n) : ∃ w,
    LetterRun.entry (b n) = [w] ∧ w.length = n+1 ∧ R5ZHeadWF.yFace.Fin w ∧
    R5ZStableY.stable w = true ∧ R5ZFullReadY.read w = some (forestY n) ∧
    (R5ZFullReadY.read w).bind (Reduced.write n) = some w ∧
    ((R5ZFullReadY.read w).bind (Reduced.write n)).map (fun d => YRestore.restoreY [d]) = some (b n) := by
  obtain ⟨d,e,l,f,s,_,r⟩ := R5ZFullReadY.family hn
  have u : (R5ZFullReadY.read d).bind (Reduced.write n) = some d := by
    rw [r,Option.bind_some,write_family (by omega) e]
  refine ⟨d,e,l,f,s,r,u,?_⟩
  rw [u,Option.map_some,← e]
  exact congrArg some (YRestore.readback (R5ZYLiftPosition.epsilon (n:=n) (by omega)))
end R5ZFullWriteY
