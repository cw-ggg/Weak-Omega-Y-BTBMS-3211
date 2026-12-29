import R5TriTargetPhysical

/-! Recover the two genuine descents of §10 from the checked path-only start API. -/
set_option autoImplicit false
namespace R5TriTarget
open IBLP IBLP.WF030 IBLP.Shift R5TriStart R5TriFrame OmegaY.PTO
variable {K : ℕ} {X Y : Diagram} {f g : ℕ → ℕ} {c : ℕ → ℕ → ℕ}

/-- The old last row begins at zero, whereas the new last row begins in column 21. -/
theorem start_ne (a : StartRows K X f g) (h : Seed K Y c) : X ≠ Y := by
  rintro rfl
  have t := (h.rows 21 (by decide) 14 (by decide) le_rfl).left
  rw [h.last,activeLine,a.trigger.left,a.base.zero] at t
  exact (Nat.zero_lt_of_lt (h.link 20 (by decide)).2).ne t

theorem cut_ne (d : ℕ) : Tiles.floor d 7 ≠ op (F (d+1)) 8 := by
  intro e
  rw [←Tiles.raw,Tiles.step d 7] at e
  have u := congrArg List.length e
  rw [List.length_append,List.length_cons] at u
  omega

theorem two_steps (K : ℕ) (k : 0 < K) :
    ∃ Z X, Descent Z (op (F K) 8) ∧ Descent X Z ∧ Complete K (YNext.TreeBook.initial K 0) X := by
  cases K with
  | zero => omega
  | succ d =>
    have a := Tiles.beginRows d
    obtain ⟨X,c,p,h⟩ := a.grow
    exact ⟨_,X,(pathCases (IBLP.Path.ofPrefix (Tiles.cut d))).resolve_left (cut_ne d).symm,
      (pathCases p).resolve_left (start_ne a h),Zone.start _,R5TriSeed.full h⟩

theorem Cuts.strict (g : Cuts K) (k : 0 < K) : mu K 1 < R (op (F K) 8) := by
  obtain ⟨Z,X,d,t,h⟩ := two_steps K k
  have a := branch K 0
  have b := a.trans (desc_path a d)
  have w := g.closure.bound k (b.trans (desc_path b t)) h
  exact (w.trans (Order.succ_le_iff.mpr (des_lt (sound030.ofPath b) t))).trans_lt
    (des_lt (sound030.ofPath a) d)

end R5TriTarget
