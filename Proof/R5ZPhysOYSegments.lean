import R5ZPhysOYJoin

/-! §9.1 有限真父段串的回填，记录与实事件的精确恢复。 -/
namespace R5Z.OY.Physical
open OmegaY.Normalization.Scale
abbrev Marks := List (ℕ × Addr)

noncomputable def fill (A : Table) (q : ℕ) (b : Addr) : Marks → Column
  | [] => single A q b
  | (p,h) :: L => attach A q b (fill A p h L)

inductive Runs (A : Table) : ℕ → Addr → Marks → Prop where
  | stop {q b} (loc : Loc A q b) : Runs A q b []
  | more {q b p h L} (loc : Loc A q b) (rise : b < h)
      (turn : Turn A q b p (fill A p h L)) (rest : Runs A p h L) :
      Runs A q b ((p,h) :: L)

variable {A : Table} {x i j q p : ℕ} {b g h : Addr} {U V : Column} {L : Marks}

theorem Runs.first (r : Runs A q b L) : First (fill A q b L) q b := by
  induction r with
  | stop loc =>
    exact ⟨⟨⟨.self loc,le_rfl⟩,fun ⦃_⦄ w => w.2,fun ⦃_ _⦄ m w => (m.not_ge w.1.le).elim⟩,
      fun ⦃_ _⦄ w => w.1.le⟩
  | @more q b p h L loc _ t _ ih =>
    rw [fill]
    have f : ∀ ⦃i g⦄, attach A q b (fill A p h L) g i → i ≤ q :=
      fun ⦃_ _⦄ w => w.elim (fun z => z.1.le) (fun y => (ih.last y).trans t.left.le)
    exact ⟨⟨.inl ⟨.self loc,le_rfl⟩,fun ⦃_⦄ w =>
      (w.resolve_right fun y => t.left.not_ge (ih.last y)).2,
      fun ⦃_ _⦄ m w => (m.not_ge (f w)).elim⟩,f⟩

theorem Runs.core (r : Runs A q b L) (o : A.Ordered) (l : q < x) :
    Fits A x (fill A q b L) ∧ Bounded A q (fill A q b L) := by
  induction r with
  | @stop q b loc =>
    rw [fill]
    refine ⟨single_fits loc l,?_⟩
    intro i k
    rcases k.eq_or_lt with rfl|m
    · exact single_before le_rfl
    exact (single_before m.le).trans (o m)
  | more loc e t s ih =>
    obtain ⟨v,d⟩ := ih (t.left.trans l)
    rw [fill]
    exact ⟨attach_fits o t v s.first e d loc l,attach_bounded o t v s.first e d⟩

theorem first_record (f : First U q b) (r : RecAt U g i) :
    (i = q ∧ g = b) ∨ b < g := by
  rcases (f.last r.bit).eq_or_lt with rfl|l
  · exact .inl ⟨rfl,le_antisymm (f.recAt.top r.bit) (r.top f.recAt.bit)⟩
  exact .inr (r.later l f.recAt.bit)

theorem Runs.records (r : Runs A q b L) :
    RecAt (fill A q b L) g i ↔ (i,g) ∈ (q,b) :: L := by
  induction r with
  | @stop q b loc =>
    have f := (Runs.stop loc).first
    simp only [List.mem_singleton,Prod.mk.injEq]
    constructor
    · intro z
      exact (first_record f z).resolve_right fun y => y.not_ge z.bit.2
    rintro ⟨rfl,rfl⟩
    exact f.recAt
  | @more q b p h L loc e t s ih =>
    have f := (Runs.more loc e t s).first
    rw [List.mem_cons,Prod.mk.injEq,← ih]
    constructor
    · intro z
      rcases first_record f z with w|k
      · exact .inl w
      rw [fill] at z
      exact .inr ⟨z.bit.resolve_left fun a => k.not_ge a.2,
        fun ⦃_⦄ a => z.top (.inr a),fun ⦃_ _⦄ m a => z.later m (.inr a)⟩
    rintro (⟨rfl,rfl⟩|z)
    · exact f.recAt
    have k : b < g := by
      rcases first_record s.first z with ⟨_,rfl⟩|a
      · exact e
      exact e.trans a
    rw [fill]
    exact ⟨.inr z.bit,fun ⦃_⦄ a => a.elim (fun y => y.2.trans k.le) (fun y => z.top y),
      fun ⦃_ _⦄ m a => a.elim (fun y => y.2.trans_lt k) (fun y => z.later m y)⟩

/-- 恰在该父的可用表上取左开右闭段。下端可对全部更晚记录检查。 -/
def Event (A : Table) (M : Marks) (g : Addr) (i : ℕ) : Prop :=
  Loc A i g ∧ (∃ h, (i,h) ∈ M ∧ g ≤ h) ∧ ∀ ⦃j b⦄, i < j → (j,b) ∈ M → b < g

theorem Runs.events (r : Runs A q b L) (o : A.Ordered) :
    Pays (fill A q b L) g i ↔ Event A ((q,b) :: L) g i := by
  have v := (r.core o (Nat.lt_succ_self q)).1
  constructor
  · intro w
    obtain ⟨h,z,k⟩ := record_of_paid v w
    exact ⟨(v.shape w.1).1,⟨h,r.records.mp z,k⟩,fun ⦃_ _⦄ m a =>
      ((pays_iff v).mp w).2 m (r.records.mpr a).bit⟩
  rintro ⟨loc,⟨h,z,k⟩,a⟩
  apply (paid_segment v (r.records.mpr z)).mpr
  refine ⟨loc,k,?_⟩
  intro j c m w
  rw [← restore_records v] at w
  obtain ⟨u,d,y,e,t⟩ := w
  exact e.trans_lt (a (m.trans_le t.le) (r.records.mp y))

/-- 首底父未退出。其旧直接孩子的实父字都不低于新列。 -/
structure Entry (A : Table) (x q : ℕ) (U : Column) : Prop where
  live : ∀ ⦃i⦄, q < i → i < x → A.BelowCol q i
  siblings : ∀ ⦃i⦄, q < i → i < x → A.BelowCol q i → (∀ ⦃j⦄, A.BelowCol j i → j ≤ q) →
    ∃ X Y, Trace U x (fun _ => True) X ∧ Trace (col A i) i (fun _ => True) Y ∧ X ≤ Y

structure Admissible (A : Table) (x : ℕ) (U : Column) : Prop where
  fits : Fits A x U
  before : ∀ ⦃i⦄, i < x → Dom U (col A i) i

theorem full_screen (U : Column) : screen (fun _ => True) U = U :=
  column_eq fun _ _ => and_iff_right trivial

theorem Runs.admissible (r : Runs A q b L) (o : A.Ordered) (l : q < x)
    (a : Entry A x q (fill A q b L)) : Admissible A x (fill A q b L) := by
  obtain ⟨v,d⟩ := r.core o l
  refine ⟨v,?_⟩
  intro i k
  rcases le_or_gt i q with z|z
  · exact d z
  by_cases c : ∀ ⦃j⦄, A.BelowCol j i → j ≤ q
  · obtain ⟨X,Y,w,t,y⟩ := a.siblings z k (a.live z k) c
    have m := (trace_order v (A.fits i) w
      (t.widen k.le (fun ⦃_ _⦄ _ u => Table.lt u))).mpr y
    rw [full_screen,full_screen] at m
    intro j h u bit no
    obtain ⟨s,g,p,_,e,f⟩ := m (u.trans k) bit no
    exact ⟨s,g,p,Table.lt e,e,f⟩
  push Not at c
  obtain ⟨j,⟨g,bit⟩,m⟩ := c
  exact fun ⦃_ _⦄ _ w _ => ⟨j,g,(r.first.last w).trans_lt m,Table.lt bit,bit,
    fun y => m.not_ge (r.first.last y)⟩

theorem Admissible.ordered (o : A.Ordered) (a : Admissible A x U) :
    (A.put x U a.fits).Ordered := o.put _ fun _ k => a.before k

theorem Admissible.entry (a : Admissible A x U) (f : First U q b) : Entry A x q U := by
  constructor
  · intro i l k
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases z : A b q i
      · exact ⟨b,z⟩
      obtain ⟨j,g,m,n,w,_⟩ := a.before k l f.recAt.bit z
      exact (ih j n m (n.trans k)).trans ⟨g,w⟩
  intro i z k _ _
  obtain ⟨X,w⟩ := trace_exists a.fits (fun _ => True) i
  obtain ⟨Y,t⟩ := trace_exists (A.fits i) (fun _ => True) i
  refine ⟨X,Y,w.widen k.le (fun ⦃_ _⦄ _ y => (f.last y).trans_lt z),t,?_⟩
  apply (trace_order a.fits (A.fits i) w t).mp
  rw [full_screen,full_screen]
  exact a.before k

end R5Z.OY.Physical
