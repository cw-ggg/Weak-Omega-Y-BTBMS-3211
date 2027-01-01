import R5ZStableInflate

/-! 空链边界、实际稳定性、两次改表的中间表和提前一槽的反例。 -/
set_option maxHeartbeats 1700000
namespace R5ZStableInflate
open R5Z BTBMS R5Z.PhysBT R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT
open R5Z.History R5Z.HistRun R5ZRaisedBT

#guard isHead (letter 0)
#guard isHead (letter 2)
#guard stable (letter 2)
#guard decodeHead (letter 2) == original 2
#guard encodeHead (original 2) == letter 2
#guard pureTop 0 [] (forest [bar 0 5]) == none
#guard top 0 (fee 4) [bar 0 5] == [bar 0 5]
#guard top 0 (fee 5) [bar 0 5] == []

theorem two_changes :
    let R := [bar 0 3,bar 1 4,bar 2 5]
    let D := forest R
    let F := forest R.tail
    Inflate (decodeHead (letter 2)) (forest ([]::R)) ∧
    ∃ L, Deflate (forest ([]::R)) (original 2) L ∧ L.length = 2 ∧
      ¬ PhysBT.Bound 0 D (log 0 L) [[]] (bar 0 3) 1 F ∧
      PhysBT.Bound 0 D (log 0 L) [[]] (bar 0 3) 2 F := by
  intro R D F
  have a : Ladder 0 0 R := .step (.step (.step .nil))
  obtain ⟨p,_,L,y,l,_,_,s⟩ := history_slots (k:=2) a rfl
  rw [decoded] at y
  have v : Place 1 D [] (bar 0 3) F := here 1 [] _ R.tail
  have b := s D (.inl rfl) _ _ _ 1 v (by decide)
  have c := s D (.inl rfl) _ _ _ 2 v (by decide)
  refine ⟨p,L,y,l,fun w => ?_,c.2.mpr (.inr rfl)⟩
  rcases b.2.mp w with e|e
  · simp [F,R,Tree.empty] at e
  contradiction

end R5ZStableInflate
