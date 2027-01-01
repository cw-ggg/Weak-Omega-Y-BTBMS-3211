import R5ZFullRealYFamily
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5ZFullRealY
open R5Z R5Z.Fee R5Z.Outer R5Z.Failure R5ZStableScanY
open R5ZStableLineY (Key unit leaf base add difference)
open R5ZFullWriteY R5ZFullWriteY.Reduced
open OmegaY.Normalization.Scale Table
variable {i j k n : ℕ} {a : Key}
open R5ZFullReadY (forestY forestB)
open R5ZYLiftPosition (b)
open R5ZTipStruct (resolveTrees)

theorem write_all {w : Y} (h : 1 ≤ n) (e : LetterRun.entry (b n) = [w]) :
    writeY (forestY n) = some w := by
  rw [agree h,write_family h e]

theorem budget_all {w : Y} (h : 1 ≤ n) (e : LetterRun.entry (b n) = [w]) (m : ℕ) :
    writeBudget m (forestY n) = if n ≤ m then some w else none := by
  rw [agree_budget h,write_family h e]

/-- 弱原字的唯一实头经满价读树、逐行逆写与回冠复原。 -/
theorem round_family (h : 2 ≤ n) : ∃ w, LetterRun.entry (b n) = [w] ∧
    w.length = n+1 ∧ R5ZHeadWF.yFace.Fin w ∧ R5ZStableY.stable w = true ∧
    R5ZFullReadY.read w = some (forestY n) ∧
    (R5ZFullReadY.read w).bind (writeBudget n) = some w ∧
    (R5ZFullReadY.read w).bind writeY = some w ∧
    ((R5ZFullReadY.read w).bind writeY).map (fun d => YRestore.restoreY [d]) = some (b n) := by
  obtain ⟨w,e,l,f,s,_,r⟩ := R5ZFullReadY.family h
  refine ⟨w,e,l,f,s,r,?_⟩
  rw [r,Option.bind_some,Option.bind_some,budget_all (by omega) e,if_pos le_rfl,
    write_all (by omega) e,Option.map_some,← e]
  exact ⟨rfl,rfl,congrArg some (YRestore.readback (R5ZYLiftPosition.epsilon (n:=n) (by omega)))⟩

/-- 预算为 n 即可。两向换树仍用上游结构预算 2n+3。 -/
theorem two_passes (h : 2 ≤ n) : ∃ w, LetterRun.entry (b n) = [w] ∧
    R5ZHeadWF.yFace.Fin w ∧ R5ZStableY.stable w = true ∧
    (∀ r, (R5ZFullReadY.read w).bind (resolveTrees yCodec bCodec (go r) w (2*n+3)) =
      some ([],forestB n)) ∧
    (∀ q d, (resolveTrees bCodec yCodec (back q) d (2*n+3) (forestB n)).bind
      (fun a => writeBudget n a.2) = some w) ∧
    (∀ q d, (resolveTrees bCodec yCodec (back q) d (2*n+3) (forestB n)).bind
      (fun a => writeY a.2) = some w) ∧
    (R5ZFullReadY.read w).bind writeY = some w ∧ YRestore.restoreY [w] = b n := by
  obtain ⟨w,p,_,f,s,_,a,v,t⟩ := R5ZFullReadY.roundtrip h
  have u := write_all (by omega) p
  refine ⟨w,p,f,s,v,fun q d => ?_,fun q d => ?_,?_,?_⟩
  · rw [t q d,Option.bind_some]
    exact (budget_all (by omega) p n).trans (if_pos le_rfl)
  · rw [t q d,Option.bind_some];exact u
  · rw [a,Option.bind_some];exact u
  rw [← p];exact YRestore.readback (R5ZYLiftPosition.epsilon (n:=n) (by omega))
end R5ZFullRealY
