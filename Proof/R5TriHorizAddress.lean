import R5TriHorizCut

namespace R5TriHoriz.Stage
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext R5TriFrame OmegaY YNext.TreeBook
open R5TriMarks
open scoped Classical
variable {X : Diagram} {K l d m c x j : ℕ} {k : Block} {F : TreeBook.Frame} {M : Marks}
  {a s t : Row} {w : ℕ → ℕ} (b : Stage X M F c a l d k) (L : Layout K F X M)
  (T : Tails F X M (m+1) w) (p : Push F K c a l)
local notation "H" => extend F c a l
local notation "S" => p.segments
local notation "N" => build S k M

include b p

theorem firstB : (N).B c a = M.B c a := by
  have f := (S).root p.room.leaf
  have ne : a ≠ (S).last c a := by rw [last_a]; exact (Row.lt_bump _ _).ne
  have z := index_first S c a
  rw [f] at z
  rw [atB S k M le_rfl p.room.leaf ((S).retained p.room.leaf) ne,z,point,
    b.grow.fixed,b.grow.inside]
  rfl

theorem secondA : (N).A c (a.bump l) = M.A c (a.bump d) := by
  have i := growth_a p
  unfold growth at i
  rw [←last_a p,atA S k M le_rfl p.room.leaf ((S).finish c a),i,point,
    b.grow.fixed,b.grow.inside]
  rfl

omit b in
theorem secondB : (N).B c (a.bump l) = k.φ (M.B c a) := by
  rw [←last_a p,last S k M le_rfl p.room.leaf]

theorem secondPrior : (N).prior H c (a.bump l) = M.B c a := by
  rw [Marks.prior,prev_bump (p.fresh (.inl rfl)),b.firstB p]

theorem after_second (adj : Adj H c (a.bump l) j) :
    (N).A c ((a.bump l).bump j) = k.φ (M.A c (a.bump d)) := by
  obtain ⟨h,f⟩ := (S).next b.adj
  rw [last_a] at h f
  rw [adj.unique h p.ordered p.source,←f,site S k M le_rfl p.source b.adj.next]

include L

theorem addrA (e : In F c s) (le : s ≤ a) : (N).A c s = M.A c s := by
  have f := first S k M le_rfl e
  rwa [(S).root e,b.grow.valid.old _ (b.low L p e le)] at f

theorem addrB (e : In F c s) (le : s ≤ a) : (N).B c s = M.B c s := by
  rcases le.eq_or_lt with rfl|lt
  · exact b.firstB p
  have f := last S k M le_rfl e
  rwa [last_other p e lt.ne,b.grow.valid.old _ (b.before L p e lt)] at f

theorem addrPrior (e : In F c s) (le : s ≤ a) : (N).prior H c s = M.prior F c s := by
  have f := prior S k M le_rfl p.source s
  have l := (L.leaf p.source e).pair.first.lt.trans (b.low L p e le)
  rwa [(S).root e,b.grow.valid.old _ l] at f

theorem nextA (e : In F c s) (le : s ≤ a) (adj : Adj H c s j) :
    ∃ i, Adj F c s i ∧ (N).A c (s.bump j) = M.A c (s.bump i) := by
  rcases le.eq_or_lt with rfl|lt
  · refine ⟨d,b.adj,?_⟩
    rw [adj.unique (p.fresh (.inl rfl)) p.ordered p.source,b.secondA p]
  obtain ⟨i,_,h⟩ := p.base.follow p.source e
  have u := (S).next h |>.1
  rw [last_other p e lt.ne] at u
  have z := h.stop p.room.leaf lt
  have m₀ := h.next.resolve_right (z.trans_lt (p.base.bounded p.source p.room.leaf)).ne
  exact ⟨i,h,by rw [adj.unique u p.ordered p.source,b.addrA L p m₀ z]⟩

theorem single (e : In F c s) (lo : k.P ≤ M.A c s) : (S).last c s = s := by
  apply last_other p e
  intro f
  exact (b.low L p e f.le).not_ge (b.grow.valid.ctrl.minimum.trans lo)

#print axioms firstB
#print axioms secondA
#print axioms secondB
#print axioms secondPrior
#print axioms after_second
#print axioms addrA
#print axioms addrB
#print axioms addrPrior
#print axioms nextA
#print axioms single
end R5TriHoriz.Stage
