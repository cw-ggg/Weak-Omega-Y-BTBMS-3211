import R5TriCellsPair

namespace R5TriCells
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock YNext YNext.TreeBook OmegaY R5TriFrame
variable {F H : Frame} {c x y i j K : ℕ} {k : Block} {M N : Marks} {s t : Row}
  {S : Segments F H c} {r : Line}

namespace Pair
variable (p : Pair S k M N x y s)
include p
local notation "D" => gap k (M.A x s) (M.B x s)
local notation "P" => Arc k (M.A x s) (M.B x s)
local notation "A" => M.A y s
local notation "B" => M.B y s

theorem fromA (old : StraightA F M x y s (k.row A)) (g : S.child x s t)
    (d : i ≤ D) (f : P i = N.A x t) (b : P (i+1) = N.B x t)
    (row : Member k A i r) : StraightA H N x y t r := by
  refine ⟨p.cells row old.toCells g d f ?_,?_,?_⟩
  · simpa only [old.pivot,old.center] using row.fresh
  · rw [row.pivot,old.pivot,old.center,f]
  rw [row.center,old.pivot,old.center,b]

theorem interior (old : StraightA F M x y s (k.row A)) (g : S.child x s t)
    (d : i < D) (f : P i = N.A x t) (b : P (i+1) = N.B x t)
    (row : Member k A (i+1) r) : StraightB H N x y t r := by
  have fresh : ∀ j, j < i+1 → Cell r (P j) (P (j+1)) (k.φ A+j) := by
    simpa only [old.pivot,old.center] using row.fresh
  refine ⟨p.cells row old.toCells g d.le f (fun j e => fresh j (Nat.lt_succ_of_lt e)),?_,?_,?_⟩
  · rw [←f,←b,p.target p.source le_rfl g d.le f]
    exact fresh i (Nat.lt_succ_self _)
  · rw [row.pivot,old.pivot,old.center,b]
  intro n a
  have l := (S.bounds g).2.lt_of_ne (fun eq => d.ne ((p.endSlot p.source g d.le b).mpr eq))
  have m := S.leaf p.source (S.finish x _)
  have e : In H x (Row.bump t n) := by
    rcases a.next with e|e
    · exact e
    exact ((S.post.bounded p.src.bound m).not_ge (e.symm.trans_le (a.stop m l))).elim
  have w := (S.interval p.source).mpr ⟨e,(S.bounds g).1.trans (Row.lt_bump t n).le,a.stop m l⟩
  obtain ⟨j,q,z,_⟩ := p.src.slot p.source w
  have eq := p.src.step p.source w d.le b q z (prev_bump a)
  rw [row.center,old.pivot,old.center,←z,eq]

theorem fromB (old : StraightB F M x y s (k.row B)) (row : Member k B 0 r)
    (follow : ∃ n, Adj F x s n) : StraightB H N x y (S.last x s) r := by
  obtain ⟨i,d,f,b⟩ := p.src.slot p.source (S.finish x s)
  have z := (p.endSlot p.source (S.finish x s) d b).mpr rfl
  subst i
  refine ⟨p.cells row old.toCells (S.finish x s) d f
      (fun _ l => row.old old.last l.le),?_,?_,?_⟩
  · rw [←f,←b,p.target p.source le_rfl (S.finish x s) d f]
    exact row.old old.last d
  · rw [row.pivot,Arc.start,old.pivot,p.src.last p.source]
  intro n a
  obtain ⟨j,e⟩ := follow
  have w := S.next e
  have z := a.unique w.1 S.post p.src.bound
  subst n
  have edge := p.src.left w.1.next
  unfold Marks.prior at edge
  rw [prev_bump w.1,p.src.last p.source,←w.2,p.src.first e.next] at edge
  rw [row.center,old.pivot,old.center j e,←w.2,p.src.first e.next]
  exact (Arc.thin edge).2

/-- Both straight rows of every child. The final B row comes from the old B,
all other rows of the interval come from the old A. -/
theorem rows (h : AtBlock k) (sound : Sound F K)
    (a : StraightA F M x y s (k.row A)) (b : StraightB F M x y s (k.row B))
    (ha : k.P ≤ A) (ab : A < B) (hb : B < k.X.length)
    (last : S.last x s = S.last y s) (g : S.child x s t) :
    StraightA H N x y t (line (out k) (N.A y t)) ∧
    StraightB H N x y t (line (out k) (N.B y t)) := by
  obtain ⟨i,d,f,w⟩ := p.src.slot p.source g
  have member (j : ℕ) (q : j ≤ D) : Member k A j (line (out k) (k.φ A+j)) :=
    grow h (h.complex ha (ab.trans hb) a.large) (by rw [a.pivot,a.center];exact q)
  constructor
  · rw [p.target p.source le_rfl g d f]
    exact p.fromA a g d f w (member i d)
  rcases d.eq_or_lt with eq|lt
  · have t' := (p.endSlot p.source g d w).mp eq
    subst t
    have r : N.B y (S.last x s) = k.φ B := by
      rw [last,p.dst.last (S.orig.shape p.arrow).2.2.2]
    rw [r]
    obtain ⟨n,_,adj⟩ := sound.follow p.src.oldBound p.source
    exact p.fromB b (grow h (h.complex (ha.trans ab.le) hb b.large) (Nat.zero_le _)) ⟨n,adj⟩
  rw [p.targetB g lt f]
  exact p.interior a g lt f w (member (i+1) lt)

end Pair

/-- A common interface for the horizontal copy and the root and right columns
at a vertical cut. The controlling prefix may have replaced the old tail. -/
theorem restore {X : Diagram} (old : Layout K F X M) (h : AtBlock k)
    (src : Column S k M N x) (dst : Column S k M N y) (m : MaxIn F s x y)
    (ha : k.P ≤ M.A y s) (hb : M.B y s < k.X.length)
    (same : ∀ v, 0 < v → v ≤ M.B y s → k.row v = line X v)
    (above : c ≤ x → k.P ≤ M.B y 0)
    (last : S.last x s = S.last y s) (g : S.child x s t) :
    StraightA H N x y t (line (out k) (N.A y t)) ∧
    StraightB H N x y t (line (out k) (N.B y t)) := by
  obtain ⟨_,w,_,u⟩ := S.orig.shape m.edge
  have z := old.leaf w u
  have ab := z.pair.second.lt
  obtain ⟨a,b⟩ := z.parent x m
  have p : Pair S k M N x y s := by
    refine ⟨src,dst,m.edge,?_⟩
    intro r l e split
    have cx : c ≤ x := by
      apply le_of_not_gt
      intro q
      rw [S.frozen q (S.start x r),S.frozen q (S.finish x r)] at split
      exact split.false
    have n := (S.orig.shape (S.orig.lower m.edge l e)).2.2.2
    have q := (old.leaf w n).pair.second
    have cap : M.B y r ≤ M.B y s := by
      rcases e.eq_or_lt with rfl|f
      · exact le_rfl
      exact ((old.toSite w (.inl u) (.inr n) f).1.trans ab).le
    apply Exact.inserted_edge h ((above cx).trans ((old.head w (.inl n)).trans q.lt).le)
      (cap.trans_lt hb)
    refine ⟨q.lt,(cap.trans_lt hb).le,?_⟩
    change (k.row _).father = _
    rw [same _ (Nat.zero_lt_of_lt q.lt) cap,q.father]
  exact p.rows h old.frame (by rw [same _ (h.pos.trans_le ha) ab.le];exact a) (by rw [same _ (Nat.zero_lt_of_lt ab) le_rfl];exact b)
    ha ab hb last g

end R5TriCells
