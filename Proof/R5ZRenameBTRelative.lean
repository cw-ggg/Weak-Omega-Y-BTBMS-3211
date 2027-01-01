import R5ZRenameBTGuard

/-! 实际换名后，绝对界和整片标准性都可消去，只剩局部试验。 -/
set_option maxHeartbeats 1700000
namespace R5ZRenameBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5Z.Cantor
open R5Z.Cantor.Codec (forests forest_ready forests_ok)
open scoped Ordinal


variable {S : List Forest} {f : Map} {x y a b d : Forest}

theorem from_bound (t : DoubleBlock d) (l : Local d) (b : Bounded d) : Supplied d := by
  obtain ⟨a,g⟩ := b
  obtain ⟨n,_,_,w⟩ := R5WEqualityWindow.cofinal a
  obtain ⟨s,e⟩ := anchor_strong n
  have k : best d < adjoin (anchor n).val.val d := lt_of_lt_of_le
    (g.trans_lt (show a.val.val < (anchor n).val.val from w))
    (R5ZPaste.prefix_le (List.prefix_append _ _))
  exact ((R5ZBTAdmit.install_iff s t).mp (admit_at s t l (by rw [e];simp) k)).1

theorem Result.relative (r : Result S f x y) (v : Table.Valid B.score S) (h : On S f)
    (u : Supplied x) : Supplied y ↔ Local y := by
  refine ⟨fun b => ⟨start_legal b,interior b⟩,fun l => ?_⟩
  have p := (shape r u.1).1
  have g : Standard y := by
    intro z m
    obtain ⟨a,e⟩ := r.native _ (by rw [values_eq];exact m)
    exact ⟨a,e.symm⟩
  apply from_bound p l
  rcases dichotomy g r.change.regular p l with b|b
  · exact b
  rw [Bounded,b]
  exact ⟨anchor _,(guard_fixed u.1 r v h _).mp ((best_primary u.1).trans (bound u).le)⟩

end R5ZRenameBT
