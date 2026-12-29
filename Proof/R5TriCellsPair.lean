import R5TriCellsColumn

namespace R5TriCells
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock YNext YNext.TreeBook OmegaY R5TriFrame
variable {F H : Frame} {c x y i j : ℕ} {k : Block} {M N : Marks} {s t u a : Row}
  {S : Segments F H c} {r : Line}

/-- A fixed edge of the old frame. Only split source segments need a high
right endpoint in the target column. -/
structure Pair (S : Segments F H c) (k : Block) (M N : Marks) (x y : ℕ) (s : Row) : Prop where
  src : Column S k M N x
  dst : Column S k M N y
  arrow : F.arrow s x y
  high : ∀ ⦃a⦄, In F x a → a ≤ s → S.first x a < S.last x a →
    Inserted (out k) (k.φ (M.A y a)) (width k (M.B y a)) (k.φ (M.B y a))

namespace Pair
variable (p : Pair S k M N x y s)
include p
local notation:max "D" v:arg => gap k (M.A x v) (M.B x v)
local notation:max "P" v:arg => Arc k (M.A x v) (M.B x v)

theorem source : In F x s := (S.orig.shape p.arrow).2.2.1

theorem image (m : In F x a) (l : a ≤ s) {j : ℕ}
    (h : j ≤ gap k (M.A y a) (M.B y a)) (q : j ≤ D a) :
    Arc k (M.A y a) (M.B y a) j = k.φ (M.A y a)+j := by
  rcases (S.bounds (S.start x a)).2.eq_or_lt with e|e
  · have w := p.src.right (S.leaf m (S.start x _))
    rw [p.src.first (.inl m)] at w
    rw [e,p.src.last m] at w
    have z := (Arc.thin w).1
    rw [show j=0 by omega,Arc.start,Nat.add_zero]
  exact Arc.consecutive (p.high m l e) h

theorem target (m : In F x a) (l : a ≤ s) (h : S.child x a t)
    (q : i ≤ D a) (b : (P a) i = N.A x t) : N.A y t = k.φ (M.A y a)+i := by
  obtain ⟨u,v,_⟩ := p.src.joint p.dst (S.orig.lower p.arrow m l) h q b
  exact v.symm.trans (p.image m l u q)

theorem endSlot (m : In F x a) (h : S.child x a t)
    (q : i ≤ D a) (b : (P a) (i+1) = N.B x t) : i = D a ↔ t = S.last x a := by
  have z : (P a) (D a+1) = N.B x (S.last x a) := Arc.stop.trans (p.src.last m).symm
  constructor
  · intro eq
    rcases (S.bounds h).2.eq_or_lt with f|f
    · exact f
    have n := S.leaf m (S.finish x _)
    have w := (p.src.before (S.leaf m h) n f).1.trans (p.src.right n).lt
    rw [eq,z] at b
    exact (w.ne b.symm).elim
  intro eq
  rw [eq] at b
  exact Nat.succ.inj ((p.src.track m).equal (Nat.succ_le_succ q) le_rfl (b.trans z.symm))

theorem targetB (h : S.child x s t) (q : i < D s) (b : (P s) i = N.A x t) :
    N.B y t = k.φ (M.A y s)+(i+1) := by
  obtain ⟨u,_,v⟩ := p.src.joint p.dst p.arrow h q.le b
  obtain ⟨n,l,g,f⟩ := p.src.slot p.source (S.finish x s)
  have e := (p.endSlot p.source (S.finish x s) l f).mpr rfl
  subst n
  have w := (p.src.joint p.dst p.arrow (S.finish x s) l g).1
  exact v.symm.trans (p.image p.source le_rfl (q.trans_le w) q)

theorem startCell {v : ℕ} (row : Member k v j r) (m : In F x a) (l : a ≤ s)
    (old : Cell (k.row v) (M.prior F x a) (M.A x a) (M.prior F y a)) :
    Cell r (N.prior H x (S.first x a)) (N.A x (S.first x a)) (N.prior H y (S.first x a)) := by
  have w := p.src.left (.inl (S.leaf m (S.start x _)))
  rw [p.src.prior,p.src.first (.inl m)] at w ⊢
  rw [S.first_eq (S.orig.lower p.arrow m l),p.dst.prior]
  exact row.thin old w

theorem middleCell (m : In F x a) (l : a ≤ s) (h : S.child x a u)
    (q : j ≤ D a) (b : (P a) j = N.A x u) (e : S.first x a < u)
    (cells : ∀ d, d < j → Cell r ((P a) d) ((P a) (d+1)) (k.φ (M.A y a)+d)) :
    Cell r (N.prior H x u) (N.A x u) (N.prior H y u) := by
  have edge := S.orig.lower p.arrow m l
  obtain ⟨d,z,_⟩ := p.src.joint p.dst edge h q b
  cases j with
  | zero =>
    have w := p.src.before (S.leaf m (S.start x _)) (S.leaf m h) e
    rw [Arc.start,←p.src.first (.inl m)] at b
    exact (((p.src.right (S.leaf m (S.start x _))).lt.trans w.1).ne b).elim
  | succ j =>
    have g := ((p.src.track m).edge j (by omega)).father
    have f := ((p.dst.track (S.orig.shape edge).2.2.2).edge j (by omega)).father
    rw [b,(p.src.left (.inl (S.leaf m h))).father] at g
    rw [z,(p.dst.left (.inl (S.leaf (S.orig.shape edge).2.2.2 (S.send edge h).1))).father,
      p.image m l (Nat.le_of_succ_le d) (Nat.le_of_succ_le q)] at f
    rw [g,←b,f]
    exact cells j (Nat.lt_succ_self _)

theorem less (m : In F x a) (h : S.child x a u) (g : S.child x s t) (w : u < t)
    (q : j ≤ D a) (b : (P a) j = N.A x u) (f : (P s) i = N.A x t)
    (e : a=s) : j < i := by
  subst a
  have z := (p.src.right (S.leaf m h)).lt.trans (p.src.before (S.leaf m h) (S.leaf m g) w).1
  rw [←b,←f] at z
  exact lt_of_not_ge fun r => z.not_ge ((p.src.track m).between r (q.trans (Nat.le_succ _))).le

theorem cells {v n : ℕ} (row : Member k v n r) (old : Cells F M x y s (k.row v))
    (g : S.child x s t) (d : i ≤ D s) (f : (P s) i = N.A x t)
    (central : ∀ j, j < i → Cell r ((P s) j) ((P s) (j+1)) (k.φ (M.A y s)+j)) :
    Cells H N x y t r := by
  have access {a : Row} (m : In F x a) (l : a ≤ s) {j : ℕ} (q : j ≤ D a)
      (w : a=s → j < i) : Cell r ((P a) j) ((P a) (j+1)) (k.φ (M.A y a)+j) := by
    rcases l.eq_or_lt with rfl|l
    · exact central j (w rfl)
    exact row.old (old.right _ m l) q
  refine ⟨row.large,by rw [row.head,old.head,p.src.head],?_,?_⟩
  · intro u mu e
    obtain ⟨a,m,h⟩ := S.cover mu
    have l : a ≤ s := le_of_not_gt fun v => e.not_gt (S.strict g h v)
    rcases (S.bounds h).1.eq_or_lt with rfl|z
    · exact p.startCell row m l (old.left a m l)
    obtain ⟨j,q,b,_⟩ := p.src.slot m h
    apply p.middleCell m l h q b z
    intro w u'
    apply access m l (u'.le.trans q)
    intro eq
    rcases e.eq_or_lt with rfl|e
    · subst a
      rw [(p.src.track m).equal (q.trans (Nat.le_succ _)) (d.trans (Nat.le_succ _))
        (b.trans f.symm)] at u'
      exact u'
    exact u'.trans (p.less m h g e q b f eq)
  intro u mu e
  obtain ⟨a,m,h⟩ := S.cover mu
  have l : a ≤ s := le_of_not_gt fun v => e.le.not_gt (S.strict g h v)
  obtain ⟨j,q,b,w⟩ := p.src.slot m h
  rw [←b,←w,p.target m l h q b]
  exact access m l q (p.less m h g e q b f)

end Pair
end R5TriCells
