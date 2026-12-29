import R5TriSpliceMap
import R5TriFrameClose

namespace R5TriSplice
open OmegaY YNext YNext.TreeBook R5TriFrame IBLP IBLP.WF030 IBLP.Shift
noncomputable section
variable {F H : Frame} {M N : Marks} {K c u x y z d : ℕ} {s t b : Row} {X : Diagram} {r : Line}

/-- The part of the physical table reused from the input. At the cut itself
only the bound on the last old fan is needed. -/
structure Fixed (F : Frame) (M N : Marks) (u : ℕ) (b : Row) : Prop where
  A : ∀ x, x < u → N.A x = M.A x
  B : ∀ x, x < u → N.B x = M.B x
  sa : ∀ x, x < u → N.starA x = M.starA x
  sb : ∀ x, x < u → N.starB x = M.starB x
  head : N.B u 0 = M.B u 0
  lowA : ∀ s, In F u s → s < b → N.A u s = M.A u s
  lowB : ∀ s, In F u s → s < b → N.B u s = M.B u s
  cut : M.A u b ≤ N.A u b

namespace Fixed
variable (p : Fixed F M N u b) (P : Align F H K c u b b)
local notation "D" => paste F H c u b
include p

theorem left (l : y < u) : Copy F D M N id y :=
  ⟨strictMono_id,rfl,fun _ v => Align.left_leaf (v.trans_lt l),fun _ v => p.A _ (v.trans_lt l),
    fun _ v => p.B _ (v.trans_lt l),fun _ v => p.sa _ (v.trans_lt l),fun _ v => p.sb _ (v.trans_lt l)⟩

theorem calm (h : Calm F M u r) : Calm D N u r := by
  rcases h with h|⟨x,l,v⟩
  · exact .inl h
  refine .inr ⟨x,l,?_⟩
  rw [p.sa x l,p.A x l]
  exact v.imp_right fun ⟨s,m,e⟩ => ⟨s,m.imp_left (Align.left_in l).mpr,e⟩

include P
omit p in
theorem low_mem (l : s ≤ b) : In D u s ↔ In F u s := by
  have h := P.right_in (s := s) c
  rw [OmegaY.PTO.old_cut P.cu] at h
  exact h.trans (P.same_leaf l)

omit p in
theorem low_prev (l : t ≤ b) : prev D u t = prev F u t := by
  have e : ((D).leaves u).filter (· < t) = (F.leaves u).filter (· < t) := by
    ext s
    rw [Finset.mem_filter,Finset.mem_filter]
    exact ⟨fun ⟨m,q⟩ => ⟨(low_mem P (q.le.trans l)).mp m,q⟩,
      fun ⟨m,q⟩ => ⟨(low_mem P (q.le.trans l)).mpr m,q⟩⟩
  unfold prev
  rw [e]

theorem prior (l : t ≤ b) : N.prior D u t = M.prior F u t := by
  rw [Marks.prior,Marks.prior,low_prev P l]
  rcases prev_split F u t with e|⟨m,q⟩
  · rw [e,p.head]
  exact p.lowB _ m (q.trans_le l)

omit p in
theorem adj (l : s < b) (a : Adj D u s d) : Adj F u s d ∧ Row.bump s d ≤ b := by
  have k := a.stop ((low_mem P le_rfl).mpr P.here) l
  refine ⟨⟨⟨(low_mem P l.le).mp a.leaf,?_⟩,a.next.imp_left (low_mem P k).mp⟩,k⟩
  intro t m q
  rcases le_total t b with e|e
  · exact a.stop ((low_mem P e).mpr m) q
  exact k.trans e

theorem low_leaf (l : s < b) (i : In F u s) (q : Leaf F X M u s) : Leaf D X N u s := by
  have a := p.lowA _ i l
  have v := p.lowB _ i l
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · rw [p.prior P l.le,a]; exact q.pair.first
  · rw [a,v]; exact q.pair.second
  · rw [a]; exact p.calm q.pair.calm
  · intro x m
    have mx := (P.splice_low_max l).mp m
    have sh := P.orig.shape mx.edge
    exact (p.left (H := H) (c := c) sh.1).straightTo le_rfl sh.2.2.1
      (fun t m k => p.lowA t (P.orig.shape (P.orig.lower mx.edge m k)).2.2.2 (k.trans_lt l))
      v (fun _ k => p.prior P (k.trans l.le)) (q.parent x mx)
  · intro n
    rw [v]; exact p.calm (q.root ((P.splice_low_none l).mp n))
  intro n z d e pos j w
  obtain ⟨old,cap⟩ := adj P l w
  have r := q.fan ((P.splice_low_none l).mp n) z d e pos j old
  have k : M.A u (s.bump j) ≤ N.A u (s.bump j) := by
    rcases cap.eq_or_lt with h|h
    · rw [h]; exact p.cut
    have m := old.next.resolve_right (h.trans (P.orig.bounded P.uw P.here)).ne
    exact (p.lowA _ m h).ge
  rw [p.prior P l.le,a,v]
  exact ⟨r.pts,r.period,r.space.trans_le k,r.siblings⟩

end Fixed
end
end R5TriSplice
