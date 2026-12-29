import R5TriHorizFan

namespace R5TriHoriz
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext R5TriFrame OmegaY YNext.TreeBook
variable {X : Diagram} {q p v h cap A Q P K l d i m c x : ℕ} {k : Block} {r s : Line}
  {F : TreeBook.Frame} {M : Marks} {a t : Row} {w : ℕ → ℕ}

/-- Interface between the old frame and its actual horizontal expansion. -/
structure Stage (X : Diagram) (M : Marks) (F : TreeBook.Frame) (c : ℕ) (a : Row)
    (l d : ℕ) (k : Block) : Prop where
  adj : Adj F c a d
  path : Path X k.X
  pre : X.dropLast <+: k.X.dropLast
  grow : Growth k (M.A c a) (M.B c a) (M.A c (a.bump d)) l

theorem calm_before (L : Layout K F X M) (wc : c < F.width) (e : R5TriFrame.Site F c t)
    (m₀ : In F c a) :
    (line X (M.A c t)).count ≤ 2 ∨ (line X (M.A c t)).pivot < M.B c a := by
  rcases (L.pair wc e).calm with small|⟨x,lt,b⟩
  · exact .inl small
  right
  have f := (L.head wc (.inl m₀)).trans (L.leaf wc m₀).pair.second.lt
  rcases b with b|⟨u,site,piv⟩
  · rw [b]; exact (L.star (show x+1 < F.width by omega)).second.lt.trans ((L.gap lt wc).1.trans f)
  rw [piv]
  have wx := lt.trans wc
  apply (L.pair wx site).second.lt.trans_le
  have low := (L.earlier lt wc).trans f
  rcases site with site|rfl
  · exact ((L.below wx (.inr site)).1.trans low).le
  exact low.le

theorem stage (L : Layout K F (X++[r]) M) (wc : c < F.width) (e : Adj F c a d)
    (seek : Seek X r s)
    (pivot : s.pivot = v) (left : Shift.move X s q = M.B c a)
    (right : Shift.move X s p = M.A c (a.bump d))
    (pos : 0 < v) (fan : Fan (X++[r]) q p v i cap) (lt : l < i) (bound : v+l ≤ X.length) :
    ∃ k, Stage (X++[r]) M F c a l d k := by
  have pair := L.pair wc e.next
  have aq := (L.leaf wc e.leaf).pair.second
  have qp : Qedge (X++[r]) (M.B c a) (M.A c (a.bump d)) := by
    have g := pair.first
    rwa [Marks.prior,prev_bump e] at g
  have le : M.A c (a.bump d) ≤ X.length := by
    have y := pair.second.bound
    rw [List.length_append,List.length_singleton] at y
    have := pair.second.lt
    omega
  have sub := List.prefix_append X [r]
  have calm := calm_before L wc e.next e.leaf
  rw [lineInitial sub le (Nat.zero_lt_of_lt qp.lt)] at calm
  have old : Strip X q p v l := by
    refine ⟨(lineInitial sub (by omega) pos).symm.trans (fan.three_eq L.path pos
      ((show v ≤ X.length by omega).trans sub.length_le)),?_⟩
    intro j lj uj
    exact (lineInitial sub (by omega) (by omega)).symm.trans
      (fan.quad_eq L.path lj (by omega) ((show v+j ≤ X.length by omega).trans sub.length_le))
  obtain ⟨Z,w,b⟩ := prepare L.path seek pos pivot old bound left right
  exact ⟨block Z l,e,w,by rw [List.dropLast_concat]; exact b.prior,
    b.growth (aq.initial sub (qp.lt.le.trans le)) (qp.initial sub le) calm⟩

#print axioms calm_before
#print axioms stage
end R5TriHoriz
