import R5TriAbsorbRoot

namespace YNext.TreeBook.Segments
open OmegaY
open OmegaY.PTO (bump_degree)
open Row (bump)
variable {F H : Frame} {c x y K d : ℕ} {s t r v : Row}
variable (S : Segments F H c)

/-- Earlier sources keep just the first copy. Later sources share the entire
    interval with the target. -/
theorem prefix_iff (e : F.arrow s x y) :
    S.child x s t ↔ S.child y s t ∧ (c ≤ x ∨ t = S.first y s) := by
  constructor
  · intro h
    refine ⟨(S.send e h).1,?_⟩
    rcases le_or_gt c x with q|q
    · exact .inl q
    rw [←S.first_eq e,S.frozen q h,S.frozen q (S.start x s)]
    exact .inr rfl
  rintro ⟨h,q|rfl⟩
  · exact S.shared q e h
  rw [← S.first_eq e]; exact S.start x s

theorem parent_eq (q : c < y) (m : MaxIn F s x y) :
    S.child x s = S.child y s :=
  funext fun _ => propext ⟨fun h => (S.send m.edge h).1,S.parent q m⟩

theorem parent_last (q : c < y) (m : MaxIn F s x y) : S.last x s = S.last y s :=
  le_antisymm (S.bounds (S.send m.edge (S.finish x s)).1).2
    (S.bounds (S.parent q m (S.finish y s))).2

theorem parent_filter (q : c < y) (m : MaxIn F s x y) [DecidablePred (S.child x s)]
    [DecidablePred (S.child y s)] :
    (H.leaves x).filter (S.child x s) = (H.leaves y).filter (S.child y s) := by
  ext t
  rw [Finset.mem_filter, Finset.mem_filter]
  obtain ⟨_,_,l,r⟩ := S.orig.shape m.edge
  exact ⟨fun h => ⟨S.leaf r (S.send m.edge h.2).1,(S.send m.edge h.2).1⟩,
    fun h => ⟨S.leaf l (S.parent q m h.2),S.parent q m h.2⟩⟩

theorem singleton (q : c < y) (n : NoIn F s y) : S.first y s = S.last y s :=
  S.single q n (S.start y s)

theorem first_one (w : x < F.width) (a : In H x 1) : S.first x 1 = 1 := by
  obtain ⟨s,m,h⟩ := S.cover a
  obtain rfl := le_antisymm (S.later h) (S.orig.positive w m)
  exact le_antisymm (S.bounds h).1 (S.later (S.start x 1))

/-- An old noninitial leaf has an actual predecessor with the prescribed jump. -/
theorem predecessor (o : Sound F K) (w : x < F.width) (e : In F x s) (q : 1 < s) :
    ∃ a j, Adj F x a j ∧ bump a j = s := by
  obtain ⟨a,h,_,v,p⟩ := end_below (x:=⟨x,w⟩) (o.first w) q
  obtain ⟨j,_,b⟩ := o.follow w h
  refine ⟨a,j,b,le_antisymm (b.stop e v) (le_of_not_gt fun l => ?_)⟩
  exact (Row.lt_bump a j).not_ge (p _ (b.next.resolve_right
    (l.trans (o.bounded w e)).ne) l)

/-- Degree of entry into a segment, in both directions. The predecessor supplied
    in a `Leaf.fan` hypothesis need not itself be a marked leaf. -/
theorem bump_iff (o : Sound F K) (w : x < F.width) (e : In F x s) (a : In H x 1) :
    (∃ z, bump z d = S.first x s) ↔ ∃ z, bump z d = s := by
  rcases (o.positive w e).eq_or_lt with rfl|q
  · rw [S.first_one w a]
  obtain ⟨r,j,h,rfl⟩ := predecessor o w e q
  rw [(S.next h).2]
  constructor
  · rintro ⟨z,k⟩
    obtain rfl := bump_degree k
    exact ⟨r,rfl⟩
  rintro ⟨z,k⟩
  obtain rfl := bump_degree k
  exact ⟨_,rfl⟩

theorem no_bump (o : Sound F K) (w : y < F.width) (e : In F y s) (a : In H y 1)
    (q : c < y) (h : S.child y s t) (n : NoIn H t y) :
    (∃ z, bump z d = t) ↔ ∃ z, bump z d = s := by
  have p := (S.no_iff q h).mp n
  have k := (S.single q p h).trans (S.singleton q p).symm
  exact k.symm ▸ S.bump_iff o w e a

end YNext.TreeBook.Segments
