import R5TriQuietBand
import R5TriMarksBase
import R5TriHorizFan

/-! HZY §§7–8. The source column can lie on either side of the cut. -/
namespace R5TriQuiet.Cut
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock OmegaY YNext YNext.TreeBook R5TriFrame
open R5TriMarks (build)
variable {k : Block} {K c x y m : ℕ} {F H : TreeBook.Frame} {M : Marks} {X : Diagram}
  {v : ℕ → ℕ} (b : Cut k K F X M c) (S : Segments F H c)
local notation "N" => build S k M
include b

theorem head_image (w : x < F.width) : (N).B x 0 = k.φ (M.B x 0) := by
  rcases lt_or_ge x c with l|l
  · rw [(R5TriMarks.frozen S k M l).2.1, b.block.old _
        ((b.layout.below w (.inl rfl)).1.trans (b.early_boundary l))]
  exact R5TriMarks.head S k M l w

theorem boundary_image (w : x < F.width) :
    (N).prior H x H.limit = k.φ (M.prior F x F.limit) ∧
    (N).A x H.limit = k.φ (M.A x F.limit) ∧ (N).B x H.limit = k.φ (M.B x F.limit) := by
  rcases lt_or_ge x c with l|l
  · have e : prev H x H.limit = prev F x F.limit := by
      rw [S.limit]
      have p := R5TriMarks.prev_first S w F.limit
      rw [S.top] at p
      rcases p with ⟨u,t⟩|⟨_,t⟩
      · exact t.trans u.symm
      exact t.trans (S.frozen l (S.finish _ _))
    have p := (b.layout.boundary w).pair
    have u := b.early_boundary l
    have t := p.second.lt.trans u
    have a := R5TriMarks.frozen S k M l
    rw [b.block.old _ (p.first.lt.trans t), b.block.old _ t, b.block.old _ u]
    unfold Marks.prior
    rw [e, a.1, a.2.1, S.limit]
    exact ⟨rfl,rfl,rfl⟩
  exact R5TriMarks.boundary S k M l w

theorem star_image : (N).starA x = k.φ (M.starA x) ∧ (N).starB x = k.φ (M.starB x) := by
  rcases lt_or_ge x c with l|l
  · have e := (b.layout.star (show x+1 < F.width by have := b.root; omega)).second
    rw [b.block.old _ (e.lt.trans (b.early l)), b.block.old _ (b.early l)]
    exact (R5TriMarks.frozen S k M l).2.2
  exact R5TriMarks.star S k M l

theorem images (w : y < F.width) : AMap k F H M (N) y := by
  intro x l
  refine ⟨(b.star_image S).1.symm, ?_⟩
  intro s e
  have u := l.trans w
  refine ⟨S.first x s, ?_, ?_⟩
  · rcases e with a|rfl
    · exact .inl (S.leaf a (S.start _ _))
    exact .inr ((S.top x).trans S.limit.symm)
  rcases lt_or_ge x c with low|high
  · have t := ((b.layout.pair u e).second.lt.trans_le (b.site_le u e)).trans (b.early_boundary low)
    rw [b.block.old _ t, (R5TriMarks.frozen S k M low).1, S.frozen low (S.start _ _)]
  exact (R5TriMarks.site S k M high u e).symm

theorem boundaryRelay (w : y < F.width) (l : c ≤ y) (lt : x < y)
    (r : Relay (line X (M.B y F.limit)) (M.B x 0) (M.prior F x F.limit) (M.A x F.limit)
      (M.B x F.limit) (M.prior F y F.limit) (M.A y F.limit)) :
    Relay (line (out k) ((N).B y H.limit)) ((N).B x 0) ((N).prior H x H.limit) ((N).A x H.limit)
      ((N).B x H.limit) ((N).prior H y H.limit) ((N).A y H.limit) := by
  have u := lt.trans w
  obtain ⟨px, ax, bx⟩ := b.boundary_image S u
  obtain ⟨py, ay, by'⟩ := b.boundary_image S w
  rw [by', b.head_image S u, px, ax, bx, py, ay]
  have lo := (b.high w l).trans (b.layout.boundary w).pair.second.lt.le
  have z := b.zero u
  apply relay b.block lo (b.room (b.bound w)) _ (b.send u) (z.site (.inr rfl)) z.boundary
  rw [b.row (b.block.pos.trans_le lo) (b.bound w)]
  exact r

theorem starRelay (w : y+1 < F.width) (l : c ≤ y) (lt : x < y)
    (r : Relay (line X (M.starB y)) (M.B x 0) (M.B x F.limit) (M.starA x)
      (M.starB x) (M.B y F.limit) (M.starA y)) :
    Relay (line (out k) ((N).starB y)) ((N).B x 0) ((N).B x H.limit) ((N).starA x)
      ((N).starB x) ((N).B y H.limit) ((N).starA y) := by
  have wy : y < F.width := by omega
  have u := lt.trans wy
  rw [(b.star_image S).2, b.head_image S u, (b.boundary_image S u).2.2, (b.star_image S).1,
    (b.star_image S).2, (b.boundary_image S wy).2.2, (b.star_image S).1]
  have p := b.layout.star w
  have lo := (b.high wy l).trans ((b.layout.boundary wy).pair.second.lt.trans
    (p.first.lt.trans p.second.lt)).le
  have z := b.zero u
  apply relay b.block lo (b.room (b.star_bound w)) _ (b.send u) (z.starA (by omega)) (z.starB (by omega))
  rw [b.row (b.block.pos.trans_le lo) (b.star_bound w)]
  exact r

theorem boundary (w : y < F.width) (l : c ≤ y) (cap : M.starA y ≤ X.length) :
    Boundary K H (out k) (N) y := by
  have a := b.layout.boundary w
  obtain ⟨pq, pa, pb⟩ := b.boundary_image S w
  have hi := b.bound w
  have lo := b.high w l
  have lb := lo.trans a.pair.second.lt.le
  have z := b.zero w
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [pq, pa]
    exact b.copy_edge a.pair.first lo (a.pair.second.lt.trans hi) (z.site (.inr rfl))
  · rw [pa, pb]
    exact b.copy_edge a.pair.second lb hi z.boundary
  · rw [pa]
    exact b.calmA w (.inr rfl) lo (b.images S w)
  rcases a.extra with fan|⟨x, lt, r⟩
  · left
    dsimp only
    rw [pq, pa, pb, (b.star_image S).1]
    exact R5TriHoriz.copyFanBefore fan b.block b.pref lb (fan.space.trans_le cap)
  exact .inr ⟨x, lt, b.boundaryRelay S w l lt r⟩

theorem boundaryOfLast (cap : M.starA (F.width-1) ≤ X.length) (w : y < F.width) (l : c ≤ y) :
    Boundary K H (out k) (N) y := by
  apply b.boundary S w l
  rcases (show y ≤ F.width-1 by omega).lt_or_eq with early|eq
  · have t : y+1 < F.width := by omega
    exact ((b.layout.star t).second.lt.trans (b.star_bound t)).le
  rw [eq]
  exact cap

theorem boundaryOfTails (tails : Tails F X M m v) (w : y < F.width) (l : c ≤ y) :
    Boundary K H (out k) (N) y := by
  apply b.boundaryOfLast S _ w l
  rw [←tails.first, ←tails.last]
  exact (tails.along tails.pos le_rfl).le

theorem star (w : y+1 < F.width) (l : c ≤ y) : Star H (out k) (N) y := by
  have wy : y < F.width := by omega
  have p := b.layout.star w
  have z := b.zero wy
  have q := (b.boundary_image S wy).2.2
  obtain ⟨pa,pb⟩ := b.star_image S (x := y)
  have hi := b.star_bound w
  have lo := (b.high wy l).trans ((b.layout.boundary wy).pair.second.lt.trans p.first.lt).le
  have lb := lo.trans p.second.lt.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [q, pa]
    exact b.copy_edge p.first lo (p.second.lt.trans hi) (z.starA w)
  · rw [pa, pb]
    exact b.copy_edge p.second lb hi (z.starB w)
  · rw [pa]
    exact b.calmAt lo (p.second.lt.trans hi) p.calm (b.images S wy)
  rcases p.extra with fan|⟨x, lt, r⟩
  · left
    dsimp only
    rw [q, pa, pb]
    exact R5TriHoriz.copyFan fan b.block b.pref lb hi (Nat.lt_succ_self _)
  exact .inr ⟨x, lt, b.starRelay S w l lt r⟩

#print axioms head_image
#print axioms boundary_image
#print axioms star_image
#print axioms images
#print axioms boundaryRelay
#print axioms starRelay
#print axioms boundary
#print axioms boundaryOfLast
#print axioms boundaryOfTails
#print axioms star
end R5TriQuiet.Cut
