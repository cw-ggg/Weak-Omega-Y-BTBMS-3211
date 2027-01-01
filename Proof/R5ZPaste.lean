import R5ZPasteGap

/-! 有限字母表上的纯像判据与任意实块的单次越界归约。 -/
set_option maxHeartbeats 1800000
namespace R5ZPaste
open R5WReselectReview (Cut)
open BTBMS BTBMS.Scan BTBMS.Closure R5ZFan R5ZSupportBT
variable {d : Forest} {ws : List Forest}

theorem two_letters (n : ws ≠ []) (f : ∀ d ∈ ws, d = lift rootBT ∨ d = small) :
    Image ws ↔ Desc ws := by
  obtain ⟨a,_,e,_⟩ := R5Series.Figure.Nest.Floor.one_exists 0
  have g := (strong_raw _).mpr ((strong a).mpr (.inl e))
  have r := unit.mpr e
  have u : doubleRoot ∉ a.val.val.cols := by rw [r];decide
  have t (d : Forest) (m : d ∈ ws) : Supplied d ∧ Native (best d) ∧ Pasting d ∧ strictSupport d = [] := by
    rcases f d m with rfl|rfl
    · refine ⟨⟨by decide,.inr ⟨a,g,u,by rw [r]⟩⟩,⟨a,?_⟩,bottom_paste,by decide⟩
      rw [← r];exact cap_best ((strong_raw _).mp g).1
    obtain ⟨z,h⟩ := small_at_root g r
    exact ⟨⟨small_block,.inl ⟨a,z,(install g small_block h).1⟩⟩,small_native,small_paste,small_data.2.2⟩
  rw [R5ZSupportBT.image_iff n (fun d m => (t _ m).2.1) (fun d m => (t _ m).2.2.1)]
  refine ⟨fun h => h.1,fun h => ⟨h,fun _ m => (t _ m).1,?_⟩⟩
  intro u d v k
  rw [(t d (by rw [k];simp)).2.2.2];exact le_of_not_gt (List.not_lt_nil _)

theorem paste_failure (p : Supplied d) : ¬ Pasting d ↔ ∃ x y : Cut, Strong x.val.val ∧
    (∀ b ∈ doubles x.val.val, d ≤ b) ∧ best d < adjoin x.val.val d ∧
    x.val.val.cols <+: y.val.val.cols ∧ Miss (adjoin x.val.val d) y := by
  constructor
  · intro h;unfold Pasting at h;push Not at h
    obtain ⟨x,s,l,k,w⟩ := h
    obtain ⟨y,u,v⟩ := (paste_miss p.1 s l k).mp w
    exact ⟨x,y,s,l,k,u,v⟩
  rintro ⟨x,y,s,l,k,u,v⟩ j
  exact (paste_miss p.1 s l k).mpr ⟨y,u,v⟩ (j x s l k)

theorem checked_read (w : List Forest) : accepts w = true ↔
    ∃! x : Cut, leaf x.val.val ∧ scanLetters x.val.val = w ∧ joinLetters w = x.val.val := by
  rw [accepts_iff]
  constructor
  · rintro ⟨x,l,rfl⟩
    exact ⟨x,⟨l,rfl,join_scan l.1⟩,fun _ h => raw_injective (h.2.2.symm.trans (join_scan l.1))⟩
  rintro ⟨x,⟨l,t,_⟩,_⟩;exact ⟨x,l,t⟩
end R5ZPaste
