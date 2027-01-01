import R5ZPhysOYSegments

/-! §9.1 从原生列抽取合格段串，再从段串唯一恢复原生数字。 -/
namespace R5Z.OY.Physical
open OmegaY.Normalization.Scale
open OmegaY.Expansion.Dynamics (Expr)
variable {A : Table} {x q p i m n : ℕ} {b h : Addr} {U V : Column} {L : Marks}
  {s : Expr} {w : 0 < len s} {X Y : List ℕ}

def slice (U : Column) (p : ℕ) : Column := fun g i => i ≤ p ∧ U g i

theorem slice_fits (v : Fits A x U) (p : ℕ) : Fits A x (slice U p) := by
  refine ⟨fun ⦃_ _⦄ w => v.shape w.2,?_,fun ⦃_ _ _⦄ w z e => ⟨w.1,v.lower w.2 z e⟩,
    v.finite.subset fun _ y => ⟨_,y.choose_spec.2⟩,?_⟩
  · intro h i g j y l k
    exact (and_iff_right (l.le.trans y.1)).trans (v.branch y.2 l k)
  intro h i w
  have t : Agree (slice U p) U i := fun ⦃_ _⦄ l => and_iff_right (l.le.trans w.1)
  exact t.dom.trans (v.localOrder w.2)

theorem slice_turn (o : A.Ordered) (r : RecAt (col A x) b q)
    (t : Next (col A x) b p) : Turn A q b p (slice (col A x) p) := by
  obtain ⟨h,e,y⟩ := t.1
  have l : p < q := by
    rcases lt_trichotomy p q with m|rfl|m
    · exact m
    · exact (e.not_ge (r.top y)).elim
    exact (e.not_gt (r.later m y)).elim
  obtain ⟨u,a,c,_,d⟩ := turn_path o r.bit l t
  have v := slice_fits (A.fits x) p
  obtain ⟨X,z⟩ := trace_exists v (b < ·) (p+1)
  obtain ⟨Y,k⟩ := trace_exists (A.fits u) (b < ·) u
  refine ⟨u,X,Y,a,c,z,k,?_⟩
  apply (trace_order v (A.fits u)
    (z.widen (next_lt c) (fun ⦃_ _⦄ _ w => Nat.lt_succ_of_le w.1)) k).mp
  rintro i g m ⟨b0,_,w⟩ no
  obtain ⟨j,g',l',m',n,f⟩ := d m ⟨b0,w⟩ no
  exact ⟨j,g',l',m',n,fun y => f ⟨y.1,y.2.2⟩⟩

theorem read_records (o : A.Ordered) (r : RecAt (col A x) b q) :
    ∃ L, Runs A q b L ∧ fill A q b L = slice (col A x) q := by
  induction q using Nat.strongRecOn generalizing b with
  | ind q ih =>
    have v := A.fits x
    have loc := (v.shape r.bit).1
    have sub : ∀ {g i}, single A q b g i → slice (col A x) q g i :=
      fun w => ⟨w.1.le,single_sub v r.bit w⟩
    have low : ∀ {g i}, slice (col A x) q g i → g ≤ b → single A q b g i :=
      fun w k => ⟨Table.Foot.stem w.2 r.bit w.1 k,k⟩
    by_cases ex : ∃ i, i < x ∧ ∃ g, b < g ∧ A g i x
    · obtain ⟨p,_,z,last⟩ := last_on ex
      have t : Next (col A x) b p := ⟨z,fun ⦃_ _⦄ e y => last _ (Table.lt y) ⟨_,e,y⟩⟩
      have c := slice_turn o r t
      obtain ⟨h,e,f⟩ := Next.record v t
      obtain ⟨L,s,a⟩ := ih p c.left f
      refine ⟨(p,h)::L,.more loc e (by rw [a]; exact c) s,?_⟩
      rw [fill,a]
      apply column_eq
      intro g i
      refine ⟨fun w => w.elim (fun y => sub y) (fun y => ⟨y.1.trans c.left.le,y.2⟩),?_⟩
      intro w
      rcases le_or_gt g b with m|m
      · exact .inl (low w m)
      exact .inr ⟨t.2 m w.2,w.2⟩
    exact ⟨[],.stop loc,column_eq fun g i => ⟨fun y => sub y,fun w =>
      low w (le_of_not_gt fun m => ex ⟨i,Table.lt w.2,g,m,w.2⟩)⟩⟩

variable {B : Table}

theorem move_path (same : A.Same B x) (l : q < x) (a : Path A b q p) : Path B b q p := by
  induction a with
  | refl => exact .refl
  | tail y c ih =>
    rw [same.colEq ((path_le y).trans_lt l)] at c
    exact .tail ih c

theorem move_turn (same : A.Same B x) (l : q < x) (t : Turn A q b p V) : Turn B q b p V := by
  obtain ⟨u,X,Y,a,c,z,k,d⟩ := t
  rw [same.colEq ((path_le a).trans_lt l)] at c k
  exact ⟨u,X,Y,move_path same l a,c,z,k,d⟩

theorem move_single (same : A.Same B x) (l : q < x) : single A q b = single B q b :=
  column_eq fun _ _ => and_congr_left fun _ => Table.Foot.same same l

theorem Runs.move (r : Runs A q b L) (same : A.Same B x) (l : q < x) :
    Runs B q b L ∧ fill B q b L = fill A q b L := by
  induction r with
  | stop z => exact ⟨.stop ((same.loc l).mp z),move_single same.symm l⟩
  | more z e t _ ih =>
    obtain ⟨s,a⟩ := ih (t.left.trans l)
    refine ⟨.more ((same.loc l).mp z) e (by rw [a]; exact move_turn same l t) s,?_⟩
    rw [fill,fill,a]
    unfold attach
    rw [move_single same l]

theorem Admissible.read (o : A.Ordered) (a : Admissible A x U) (f : First U q b) :
    ∃ L, Runs A q b L ∧ fill A q b L = U := by
  have z : col (A.put x U a.fits) x = U := column_eq fun _ _ => Table.put_last a.fits
  obtain ⟨L,r,d⟩ := read_records (a.ordered o) (q := q) (b := b) (x := x)
    (by rw [z]; exact f.recAt)
  obtain ⟨s,k⟩ := r.move (Table.put_same a.fits) (a.fits.shape f.recAt.bit).2
  rw [z] at d
  exact ⟨L,s,k.trans (d.trans (column_eq fun _ _ => ⟨And.right,fun y => ⟨f.last y,y⟩⟩))⟩

/-- 空列开新根。非空时只给旧表、段端点和旧栈上的字序条件。 -/
def Plan (A : Table) (x : ℕ) (U : Column) : Prop :=
  U = (fun _ _ => False) ∨ ∃ q b L, q < x ∧ Runs A q b L ∧
    Entry A x q (fill A q b L) ∧ U = fill A q b L

theorem plan_iff (o : A.Ordered) : Plan A x U ↔ Admissible A x U := by
  constructor
  · rintro (rfl|⟨q,b,L,l,r,e,rfl⟩)
    · exact ⟨fits_zero _ _,fun ⦃_⦄ _ ⦃_ _⦄ _ w => w.elim⟩
    exact r.admissible o l e
  intro a
  by_cases ex : ∃ h i, U h i
  · obtain ⟨_,_,y⟩ := ex
    obtain ⟨q,b,f⟩ := has_first a.fits y
    obtain ⟨L,r,d⟩ := a.read o f
    exact .inr ⟨q,b,L,(a.fits.shape f.recAt.bit).2,r,d.symm ▸ a.entry f,d.symm⟩
  exact .inl (column_eq fun g i => iff_false_intro fun y => ex ⟨g,i,y⟩)

abbrev digit (s : Expr) (w : 0 < len s) (m : ℕ) := col (code (snoc s w m)) (len s)

theorem digit_admissible (w : 0 < len s) (m : ℕ) : Admissible (code s) (len s) (digit s w m) := by
  have same := snoc_pre w m
  refine ⟨same.fits le_rfl ((code (snoc s w m)).fits (len s)),?_⟩
  intro i k
  rw [← same.colEq k]
  exact code_order _ k

open OmegaY.Normalization.Scale.Table in
theorem plan_digit (w : 0 < len s) : Plan (code s) (len s) U ↔ ∃! m, digit s w m = U := by
  rw [plan_iff (code_order s)]
  constructor
  · intro a
    obtain ⟨m,e⟩ := repr_last w _ rfl (put_same a.fits) (a.ordered (code_order s))
    have f : digit s w m = U := by
      unfold digit
      rw [← e]
      exact column_eq fun _ _ => put_last a.fits
    refine ⟨m,f,?_⟩
    intro n y
    have d : digit s w n = digit s w m := y.trans f.symm
    exact le_antisymm (snoc_le.mp (show Dom (digit s w n) (digit s w m) (len s) by
      rw [d]; exact Dom.refl _ _)) (snoc_le.mp (show Dom (digit s w m) (digit s w n) (len s) by
      rw [d]; exact Dom.refl _ _))
  rintro ⟨m,rfl,_⟩
  exact digit_admissible w m

def Word (s : Expr) (w : 0 < len s) (m : ℕ) (X : List ℕ) : Prop :=
  Trace (digit s w m) (len s) (fun _ => True) X

theorem word_order (u : Word s w m X) (v : Word s w n Y) : X ≤ Y ↔ m ≤ n := by
  rw [← trace_order (digit_admissible w m).fits (digit_admissible w n).fits u v,
    full_screen,full_screen]
  exact snoc_le

theorem word_iff (w : 0 < len s) :
    (∃ U, Plan (code s) (len s) U ∧ Trace U (len s) (fun _ => True) X) ↔
      ∃! m, Word s w m X := by
  constructor
  · rintro ⟨U,a,y⟩
    obtain ⟨m,rfl,_⟩ := (plan_digit w).mp a
    refine ⟨m,y,?_⟩
    intro n z
    exact le_antisymm ((word_order z y).mp le_rfl) ((word_order y z).mp le_rfl)
  rintro ⟨m,z,_⟩
  exact ⟨_,(plan_iff (code_order s)).mpr (digit_admissible w m),z⟩

end R5Z.OY.Physical
