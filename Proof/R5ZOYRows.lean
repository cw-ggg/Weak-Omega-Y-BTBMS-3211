import ScaleFinite
import ScaleAdjoin

/-! 真行的付款父、记录反写与跨间隙重号。 -/
namespace R5Z.OY
open OmegaY.Normalization.Scale
open OneY.Normalization (push)

variable {A B : Table} {x i j n a d : ℕ} {h g : Addr} {U : Column}

/-- `i` 是在地址 `g` 真正付款的最晚父。 -/
def Pays (U : Column) (g : Addr) (i : ℕ) : Prop :=
  U g i ∧ ∀ ⦃j⦄, U g j → j ≤ i

/-- 从右到左的一条严格记录。 -/
structure RecAt (U : Column) (h : Addr) (i : ℕ) : Prop where
  bit : U h i
  top : ∀ ⦃g⦄, U g i → g ≤ h
  later : ∀ ⦃j g⦄, i < j → U g j → g < h

/-- 实际付款段的下端是所有较晚位置的最高要求，空集不给下端。 -/
theorem pays_iff (v : Fits A x U) :
    Pays U g i ↔ U g i ∧ ∀ ⦃j h⦄, i < j → U h j → h < g := by
  constructor
  · rintro ⟨u,b⟩
    refine ⟨u,?_⟩
    intro j h l y
    by_contra! e
    have root := (v.shape u).1.root
    have old : A g g.q j := by
      have t : U g g.q := by
        rcases root.eq_or_lt with r|r
        · rwa [r]
        exact (v.branch u r le_rfl).mpr ((v.shape u).1.source r)
      exact (v.branch y (root.trans_lt l) e).mp t
    exact l.not_ge (b (v.lower y (Loc.of_bit old) e))
  rintro ⟨u,b⟩
  refine ⟨u,?_⟩
  intro j y
  exact le_of_not_gt fun l => lt_irrefl _ (b l y)

theorem payer_antitone (v : Fits A x U) (p : Pays U g i) (q : Pays U h j)
    (e : g ≤ h) : j ≤ i :=
  le_of_not_gt fun l => ((pays_iff v).mp p).2 l q.1 |>.not_ge e

theorem paid_segment (v : Fits A x U) (r : RecAt U h i) :
    Pays U g i ↔ Loc A i g ∧ g ≤ h ∧ ∀ ⦃j b⦄, i < j → U b j → b < g := by
  rw [pays_iff v]
  exact ⟨fun t => ⟨(v.shape t.1).1,r.top t.1,t.2⟩,
    fun t => ⟨v.lower r.bit t.1 t.2.1,t.2.2⟩⟩

theorem record_of_paid (v : Fits A x U) (p : Pays U g i) :
    ∃ h, RecAt U h i ∧ g ≤ h := by
  obtain ⟨h,y,b⟩ := max_on (s := {t | U t i})
    (v.finite.subset fun _ e => ⟨_,e⟩) ⟨g,p.1⟩
  exact ⟨h,⟨y,fun ⦃_⦄ t => b _ t,fun ⦃_ _⦄ e w => (((pays_iff v).mp p).2 e w).trans_le
    (b g p.1)⟩,b g p.1⟩

/-- 回填写成阈值谓词。每个记录只贡献自己的有限截断。 -/
def restore (A : Table) (R : Column) : Column := fun g j =>
  ∃ i h, R h i ∧ g ≤ h ∧ A.Foot g j i

theorem restore_records (v : Fits A x U) : restore A (RecAt U) = U := by
  apply column_eq
  intro g j
  constructor
  · rintro ⟨i,h,r,e,ft⟩
    rcases ft with ⟨rfl,t⟩|t
    · exact v.lower r.bit t e
    exact (v.branch r.bit (Table.lt t) e).mpr t
  intro y
  obtain ⟨i,_,z,b⟩ := last_on (P := U g) ⟨j,(v.shape y).2,y⟩
  have p : Pays U g i := ⟨z,fun ⦃_⦄ w => b _ (v.shape w).2 w⟩
  obtain ⟨h,r,e⟩ := record_of_paid v p
  refine ⟨i,h,r,e,?_⟩
  rcases (p.2 y).eq_or_lt with rfl|l
  · exact .self (v.shape y).1
  exact .inr ((v.branch r.bit l e).mp y)

theorem records_injective {V : Column} (v : Fits A x U) (w : Fits A x V)
    (e : RecAt U = RecAt V) : U = V := by
  rw [← restore_records v,← restore_records w,e]

/-- 旧行的实际付款父在复制时只改号，允许插入新行。 -/
theorem slide_pays (s : A.Slide B a d n) (l : x < n) (b : a < x) :
    Pays (col B (push a d x)) (g.map (push a d)) (push a d i) ↔
      Pays (col A x) g i := by
  rw [pays_iff (B.fits _), pays_iff (A.fits _)]
  constructor
  · rintro ⟨p,t⟩
    exact ⟨s.reflect l p,fun ⦃_ _⦄ e y =>
      (Addr.strict s.strict).lt_iff_lt.mp (t (s.strict e) (s.carry l y))⟩
  rintro ⟨p,t⟩
  refine ⟨s.carry l p,?_⟩
  intro j h e y
  obtain ⟨k,u,o⟩ := Table.Span.push_range b (Table.lt y)
  obtain ⟨_,r,z,w⟩ := s.back l u o y
  exact w.trans_lt (Addr.strict s.strict (t (s.strict.lt_iff_lt.mp (e.trans_le o.cap)) z))

/-- 复制后的每一严格记录都来自旧记录，连地址一同升号。 -/
theorem slide_records (s : A.Slide B a d n) (l : x < n) (b : a < x) :
    RecAt (col B (push a d x)) g j ↔
      ∃ i h, RecAt (col A x) h i ∧ j = push a d i ∧ g = h.map (push a d) := by
  constructor
  · intro r
    obtain ⟨i,u,o⟩ := Table.Span.push_range b (Table.lt r.bit)
    obtain ⟨_,h,y,w⟩ := s.back l u o r.bit
    have ji := o.cap.eq_or_lt.resolve_right (fun e => (r.later e (s.carry l y)).not_ge w)
    subst j
    have hg := le_antisymm (r.top (s.carry l y)) w
    subst g
    exact ⟨i,h,⟨y,fun ⦃_⦄ t => (Addr.strict s.strict).le_iff_le.mp (r.top (s.carry l t)),
      fun ⦃_ _⦄ e z => (Addr.strict s.strict).lt_iff_lt.mp (r.later (s.strict e) (s.carry l z))⟩,
      rfl,rfl⟩
  rintro ⟨i,h,r,rfl,rfl⟩
  have p := (slide_pays (g := h) (i := i) s l b).mpr
    ((pays_iff (A.fits x)).mpr ⟨r.bit,r.later⟩)
  refine ⟨p.1,?_,((pays_iff (B.fits _)).mp p).2⟩
  intro g z
  obtain ⟨_,t,y,e⟩ := s.back l (Table.lt r.bit) (.last s.strict i) z
  exact e.trans ((Addr.strict s.strict).monotone (r.top y))

end R5Z.OY
