import R5TriCellsPath
import R5TriFrameChain
import R5TriAbsorbSegments

namespace R5TriCells
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock YNext YNext.TreeBook OmegaY R5TriFrame
variable {F H : Frame} {c x y i j : ℕ} {k : Block} {M N : Marks} {s t u : Row}
  {S : Segments F H c}

/-- Geometry only, with no line-shape or calmness conditions. -/
structure Column (S : Segments F H c) (k : Block) (M N : Marks) (x : ℕ) : Prop where
  oldBound : x < F.width
  bound : x < H.width
  head : N.B x 0 = k.φ (M.B x 0)
  first : ∀ ⦃s⦄, Site F x s → N.A x (S.first x s) = k.φ (M.A x s)
  last : ∀ ⦃s⦄, In F x s → N.B x (S.last x s) = k.φ (M.B x s)
  left : ∀ ⦃t⦄, Site H x t → Qedge (out k) (N.prior H x t) (N.A x t)
  right : ∀ ⦃t⦄, In H x t → Qedge (out k) (N.A x t) (N.B x t)

namespace Column
variable (C : Column S k M N x)
include C

theorem lower (m : In H x t) (l : t < u) : In H x (prev H x u) ∧ prev H x u < u := by
  rcases prev_split H x u with e|e
  · exact ((Row.zero_lt_one.trans_le (S.post.positive C.bound m)).not_ge
      ((prev_ge m l).trans_eq e)).elim
  exact e

theorem before {u : Row} (a : In H x t) (b : In H x u) (l : t < u) :
    N.B x t < N.A x u ∧ Under (out k) (N.B x t) (N.A x u) := by
  have h := C.left (.inl b)
  rcases (prev_ge a l).eq_or_lt with rfl|q
  · exact ⟨h.lt,.one h⟩
  have e := (C.lower a l).1
  have g := C.right e
  have f := before a e q
  exact ⟨f.1.trans (g.lt.trans h.lt),(f.2.step g).step h⟩
termination_by N.A x u
decreasing_by exact g.lt.trans h.lt

theorem between (a : In H x t) (b : In H x u) (l : t ≤ u) :
    Under (out k) (N.A x t) (N.B x u) := by
  rcases l.eq_or_lt with rfl|q
  · exact .one (C.right a)
  exact ((Under.one (C.right a)).trans (C.before a b q).2).step (C.right b)

theorem prior (s : Row) : N.prior H x (S.first x s) = k.φ (M.prior F x s) := by
  unfold Marks.prior
  rcases prev_split F x s with a|⟨m,l⟩
  · have q : prev H x (S.first x s) = 0 := by
      rcases prev_split H x (S.first x s) with e|⟨m,l⟩
      · exact e
      obtain ⟨r,u,v⟩ := S.cover m
      have g : r < s := by
        rcases lt_trichotomy r s with g|rfl|g
        · exact g
        · exact (l.not_ge (S.bounds v).1).elim
        exact (l.not_ge (S.strict (S.start x s) v g).le).elim
      have z := (prev_ge u g).trans_eq a
      have w : x < F.width := by
        exact C.oldBound
      exact ((Row.zero_lt_one.trans_le (S.orig.positive w u)).not_ge z).elim
    rw [a,q,C.head]
  have d := S.strict (S.finish x _) (S.start x s) l
  have n := S.leaf m (S.finish x _)
  have e : prev H x (S.first x s) = S.last x (prev F x s) := by
    refine le_antisymm ?_ (prev_ge n d)
    obtain ⟨m',l'⟩ := C.lower n d
    obtain ⟨r,u,v⟩ := S.cover m'
    have g : r < s := by
      rcases lt_trichotomy r s with g|rfl|g
      · exact g
      · exact (l'.not_ge (S.bounds v).1).elim
      exact (l'.not_ge (S.strict (S.start x s) v g).le).elim
    rcases (prev_ge u g).eq_or_lt with eq|q
    · rw [←eq];exact (S.bounds v).2
    exact (S.strict v (S.finish x _) q).le
  rw [e,C.last m]

local notation "D" => gap k (M.A x s) (M.B x s)
local notation "P" => Arc k (M.A x s) (M.B x s)

theorem track (m : In F x s) : Track (out k) P (D+1) := by
  apply Arc.track
  · rw [←C.first (.inl m),←C.last m]
    exact C.between (S.leaf m (S.start x _)) (S.leaf m (S.finish x _)) (S.bounds (S.start x _)).2
  rw [←C.first (.inl m),←C.last m]
  have a := S.leaf m (S.start x _)
  have b := S.leaf m (S.finish x _)
  rcases (S.bounds (S.start x s)).2.eq_or_lt with eq|q
  · rw [eq];exact (C.right b).lt
  exact (C.right a).lt.trans ((C.before a b q).1.trans (C.right b).lt)

theorem slot (m : In F x s) (h : S.child x s t) :
    ∃ i, i ≤ D ∧ P i = N.A x t ∧ P (i+1) = N.B x t := by
  have a := S.leaf m h
  have b := S.leaf m (S.finish x _)
  have tr := C.track m
  have q : Under (out k) (N.B x t) (P (D+1)) := by
    rw [Arc.stop,←C.last m]
    rcases (S.bounds h).2.eq_or_lt with eq|l
    · rw [eq];exact .refl
    exact (C.before a b l).2.step (C.right b)
  have e : P 0 ≤ N.A x t := by
    rw [Arc.start,←C.first (.inl m)]
    rcases (S.bounds h).1.eq_or_lt with eq|l
    · rw [eq]
    have f := S.leaf m (S.start x _)
    exact ((C.right f).lt.trans (C.before f a l).1).le
  obtain ⟨j,u,z⟩ := tr.index q (e.trans (C.right a).lt.le)
  cases j with
  | zero => exact ((C.right a).lt.not_ge (z.symm.trans_le e)).elim
  | succ i =>
    have w := (tr.edge i u).father
    rw [z,(C.right a).father] at w
    exact ⟨i,Nat.le_of_succ_le_succ u,w.symm,z⟩

theorem internal (m : In F x s) (h : S.child x s t) (l : S.first x s < t) :
    S.child x s (prev H x t) ∧ prev H x t < t := by
  have a := S.leaf m (S.start x _)
  obtain ⟨b,q⟩ := C.lower a l
  exact ⟨(S.interval m).mpr ⟨b,prev_ge a l,q.le.trans (S.bounds h).2⟩,q⟩

theorem step (m : In F x s) (e : S.child x s u)
    (a : i ≤ D) (b : P (i+1) = N.B x t) (d : j ≤ D) (f : P j = N.A x u)
    (r : prev H x u = t) : j = i+2 := by
  have w := C.left (.inl (S.leaf m e))
  unfold Marks.prior at w
  rw [r] at w
  have tr := C.track m
  cases j with
  | zero =>
    have g := tr.strict (Nat.succ_pos i) (Nat.succ_le_succ a)
    rw [f,b] at g
    exact (g.not_ge w.lt.le).elim
  | succ j =>
    have z := (tr.edge j (by omega)).father
    rw [f,w.father] at z
    have := tr.equal (by omega : j≤D+1) (Nat.succ_le_succ a) (z.symm.trans b.symm)
    omega

theorem prior_same (T : Column S k M N y) (e : F.arrow s x y)
    (h : S.child x s t) (l : S.first x s < t) : prev H x t = prev H y t := by
  obtain ⟨_,_,a,b⟩ := S.orig.shape e
  obtain ⟨f,q⟩ := C.internal a h l
  obtain ⟨g,r⟩ := T.internal b (S.send e h).1 ((S.first_eq e).symm.trans_lt l)
  refine le_antisymm (prev_ge (S.leaf b (S.send e f).1) q) ?_
  rcases lt_or_ge x c with u|u
  · rw [S.frozen u (S.start x s),S.frozen u h] at l
    exact l.false.elim
  exact prev_ge (S.leaf a (S.shared u e g)) r

theorem joint (T : Column S k M N y) (e : F.arrow s x y)
    {t : Row} (h : S.child x s t) {i : ℕ} (a : i ≤ D) (b : P i = N.A x t) :
    i ≤ gap k (M.A y s) (M.B y s) ∧ Arc k (M.A y s) (M.B y s) i = N.A y t ∧
    Arc k (M.A y s) (M.B y s) (i+1) = N.B y t := by
  obtain ⟨_,_,mx,my⟩ := S.orig.shape e
  have g := (S.send e h).1
  rcases (S.bounds h).1.eq_or_lt with rfl|l
  · have z := (C.track mx).equal (a.trans (Nat.le_succ _)) (Nat.zero_le _)
      (b.trans ((C.first (.inl mx)).trans Arc.start.symm))
    subst i
    obtain ⟨j,u,w,v⟩ := T.slot my g
    rw [S.first_eq e] at w v ⊢
    have r := (T.track my).equal (u.trans (Nat.le_succ _)) (Nat.zero_le _)
      (w.trans ((T.first (.inl my)).trans Arc.start.symm))
    subst j;exact ⟨u,w,v⟩
  obtain ⟨f,q⟩ := C.internal mx h l
  obtain ⟨j,u,w,v⟩ := C.slot mx f
  have z := C.step mx h u v a b rfl
  obtain ⟨d,_,r⟩ := joint T e f u w
  obtain ⟨n,p,o,k'⟩ := T.slot my g
  have r' := T.step my g d r p o (C.prior_same T e h l).symm
  rw [show i=n by omega];exact ⟨p,o,k'⟩
termination_by i
decreasing_by omega

end Column
end R5TriCells
