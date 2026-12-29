import R5TriFrameClose

/-! Restriction at the first tail or any later point. The last column
has no star pair, so its first tail supplies the missing upper bound. -/
namespace R5TriFrame
open OmegaY YNext YNext.TreeBook IBLP IBLP.WF030 IBLP.Shift
variable {K c m q p v d cap : ℕ} {F : Frame} {X Y : Diagram} {M : Marks} {s : Row}

theorem Kept.ofPrefix (e : Y <+: X) : Kept X Y Y.length :=
  ⟨le_rfl, fun _ l b => (lineInitial e b l).symm⟩

theorem Fan.trim (a : Fan X q p v d cap) (e : Y <+: X) (pos : 0 < v)
    (b : cap ≤ Y.length + 1) : Fan Y q p v d cap :=
  (Kept.ofPrefix e).fan a pos (by have := a.space; omega)

theorem Layout.tailHigh (a : Layout K F X M) (w : c < F.width) (u : Site F c s) :
    M.A c s ≤ M.B (F.width-1) F.limit := by
  have v : M.B c s ≤ M.B c F.limit := by
    rcases u with u|rfl
    · exact (a.below w (.inr u)).1.le
    exact le_rfl
  refine (a.pair w u).second.lt.le.trans (v.trans ?_)
  rcases (show c ≤ F.width-1 by omega).eq_or_lt with rfl|l
  · exact le_rfl
  have t : F.width-1 < F.width := by omega
  exact (a.earlier l t).le.trans (a.below t (.inl rfl)).1.le

theorem Layout.trimTail (a : Layout K F X M) (e : Y <+: X)
    (first : M.B (F.width-1) F.limit < M.starA (F.width-1))
    (bound : M.starA (F.width-1) ≤ Y.length) : Layout K F Y M := by
  apply (Kept.ofPrefix e).layout a (a.path.trans (IBLP.Path.ofPrefix e))
  intro y w
  rcases (show y ≤ F.width-1 by omega).eq_or_lt with rfl|l
  · exact ⟨first,bound⟩
  have u := a.star (show y+1 < F.width by omega)
  have t : F.width-1 < F.width := by omega
  have g := (a.gap l t).1.trans (a.below t (.inl rfl)).1
  exact ⟨u.first.lt,(u.second.lt.trans (g.trans first)).le.trans bound⟩

theorem Layout.workOfPrefix {v : ℕ → ℕ} (a : Layout K F X M) (e : Y <+: X)
    (t : Tails F Y M m v) : Work K F Y m := by
  refine ⟨M,a.trimTail e ?_ ?_,v,t⟩
  · rw [← t.base,← t.first]
    exact (t.step 0 t.pos).1
  rw [← t.first,← t.last]
  exact (t.along t.pos le_rfl).le

#print axioms Kept.ofPrefix
#print axioms Fan.trim
#print axioms Layout.tailHigh
#print axioms Layout.trimTail
#print axioms Layout.workOfPrefix
end R5TriFrame
