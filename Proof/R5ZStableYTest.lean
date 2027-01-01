import R5ZStableY
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
namespace R5ZStableY
open R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY R5ZRaiseGridY

theorem cases_checked :
    [[4],[4,7],[4,8],[4,8,9,12],[4,8,10,8],[4,8,11],[4,8,7,12,9]].map stable =
    [false,false,true,true,false,false,false] := by decide +kernel

theorem bit_checked : visible [4,8,11] = visible [4,8,10] ∧
    rank [4,8,11] = 7 ∧ rank [4,8,10] = 6 := by decide +kernel

theorem prices_checked : (prices [4,8,7,12,9]).map (lifted [4,8,7,12,9]) = some [1,2,4,8,7,12,8,10] ∧
    visible [4,8,7,12,9] = 5 ∧ visible [4,8,7,12,8,10] = 4 ∧
    children [4,8,7,12,9] [[4,8,5,7]] = [[4],[4,8]] := by decide +kernel

theorem sample_drop : ∃ bs, Read [4,8,7,12,9] bs ∧ [4] ∈ children [4,8,7,12,9] bs ∧
    ∀ h ∈ children [4,8,7,12,9] bs, RealHead h ∧ rank h < 10 := by
  obtain ⟨_,_,_,_,a⟩ := stage sample_head
  obtain ⟨bs,r⟩ := charged_read a (terminal_internal a sample_packet)
  refine ⟨_,r,List.mem_append_left _ sample.1,?_⟩
  have z : rank [4,8,7,12,9] = 10 := by decide +kernel
  rw [←z];exact fun _ k => checked_drop r (by decide +kernel) k

theorem bottom_finishes : Finishes [4] := by
  have r := (highRank sample_head sample.1).1
  exact .step (bs:=[]) (by decide +kernel) ⟨r,rfl,by simp [LettersOK]⟩
    (by intro _ h;change _ ∈ ([] : List (List ℕ)) at h;contradiction)

end R5ZStableY
