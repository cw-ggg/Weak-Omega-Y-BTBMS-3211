import R5ZOYRows

/-! §9.3 末款补树的单记录临界，及其与原生整数比较的等价。 -/
namespace R5Z.OY
open OmegaY.Normalization.Scale
open OmegaY.Expansion.Dynamics (Expr)
variable {A : Table} {x i q j f : ℕ} {h g : Addr} {U : Column}

def single (A : Table) (q : ℕ) (h : Addr) : Column := fun g i =>
  A.Foot g i q ∧ g ≤ h

theorem single_sub (v : Fits A x U) (y : U h q) {r : ℕ} (z : single A q h g r) : U g r := by
  rcases z with ⟨⟨rfl,t⟩|t,e⟩
  · exact v.lower y t e
  exact (v.branch y (Table.lt t) e).mpr t

theorem single_before (l : i ≤ q) : Dom (single A q h) (col A q) i := by
  intro r g t u b
  rcases u.1 with ⟨rfl,_⟩|z
  · exact (t.not_ge l).elim
  exact (b z).elim

theorem single_fits (v : Loc A q h) (l : q < x) : Fits A x (single A q h) := by
  refine ⟨fun ⦃_ _⦄ w => ⟨w.1.start,w.1.le.trans_lt l⟩,?_,?_,?_,?_⟩
  · intro g i b j y e u
    constructor
    · intro t
      exact (y.1.branch e u).mp (t.1.resolve_left (fun p => (e.trans_le y.1.le).ne p.1))
    intro t
    exact ⟨.inr ((y.1.branch e u).mpr t),u.trans y.2⟩
  · intro g i b y t u
    exact ⟨y.1.lower t u,u.trans y.2⟩
  · exact (Table.local_finite v).subset fun _ ⟨_,y⟩ => ⟨y.1.arrive,y.2⟩
  intro g i y
  exact (single_before y.1.le).trans y.1.order

/-- 只需旧发出者到达此行，之后各位置均在其底树内。 -/
theorem single_ordered (o : A.Ordered) (l : f < x) (y : A h q f)
    (stay : ∀ i, f < i → i < x → A.BelowCol f i) :
    (A.put x _ (single_fits (Table.loc y) ((Table.lt y).trans l))).Ordered := by
  apply o.put
  intro i e
  have sub : Dom (single A q h) (col A f) i :=
    fun ⦃_ _⦄ _ z b => (b (z.1.depart y z.2)).elim
  rcases lt_trichotomy i f with u|rfl|u
  · exact sub.trans (o u)
  · exact sub
  obtain ⟨b,t⟩ := stay i u e
  intro r a _ z _
  exact ⟨f,b,z.1.le.trans_lt (Table.lt y),u,t,fun w => (Table.lt y).not_ge w.1.le⟩

structure First (U : Column) (i : ℕ) (g : Addr) : Prop where
  recAt : RecAt U g i
  last : ∀ ⦃k b⦄, U b k → k ≤ i

def More (U : Column) (i : ℕ) : Prop := ∃ j b, j < i ∧ RecAt U b j

theorem has_first (v : Fits A x U) (y : U h q) : ∃ i g, First U i g := by
  obtain ⟨i,_,⟨b,w⟩,t⟩ := last_on (P := fun j => ∃ b, U b j) ⟨q,(v.shape y).2,h,y⟩
  have last : ∀ ⦃k b⦄, U b k → k ≤ i := fun ⦃_ _⦄ z => t _ (v.shape z).2 ⟨_,z⟩
  obtain ⟨g,r,_⟩ := record_of_paid (g := b) (i := i) v ⟨w,fun ⦃_⦄ z => last z⟩
  exact ⟨i,g,r,last⟩

theorem first_alone (v : Fits A x U) (r : First U i g) (m : ¬ More U i) :
    U = single A i g := by
  apply column_eq
  intro b j
  refine ⟨fun z => ?_,single_sub v r.recAt.bit⟩
  rw [← restore_records v] at z
  obtain ⟨k,a,t,e,w⟩ := z
  have eq := (r.last t.bit).eq_or_lt.resolve_right fun l => m ⟨_,_,l,t⟩
  subst k
  exact ⟨w,e.trans (r.recAt.top t.bit)⟩

theorem single_dom (v : Fits A x U) (r : First U i g) (p : Loc A q h) (l : q < x) :
    Dom (single A q h) U x ↔ q < i ∨ q = i ∧ h ≤ g := by
  constructor
  · intro d
    have y : single A q h h q := ⟨.self p,le_rfl⟩
    by_cases z : U h q
    · rcases (r.last z).eq_or_lt with rfl|w
      · exact .inr ⟨rfl,r.recAt.top z⟩
      exact .inl w
    obtain ⟨k,b,t,_,w,_⟩ := d l y z
    exact .inl (t.trans_le (r.last w))
  rintro (e|⟨rfl,e⟩) j b _ y t
  · exact ⟨i,g,y.1.le.trans_lt e,(v.shape r.recAt.bit).2,r.recAt.bit,
      fun z => e.not_ge z.1.le⟩
  exact (t (single_sub v r.recAt.bit ⟨y.1,y.2.trans e⟩)).elim

theorem dom_single (v : Fits A x U) (r : First U i g) (p : Loc A q h) (l : q < x) :
    Dom U (single A q h) x ↔ i < q ∨ i = q ∧ (g < h ∨ g = h ∧ ¬ More U i) := by
  constructor
  · intro d
    have u := r.recAt.bit
    by_cases z : single A q h g i
    · rcases z.1.le.eq_or_lt with rfl|e
      · right
        refine ⟨rfl,?_⟩
        rcases z.2.eq_or_lt with rfl|t
        · right
          refine ⟨rfl,?_⟩
          have eq := d.antisymm ((single_dom v r p l).mpr (.inr ⟨rfl,le_rfl⟩))
          rintro ⟨j,b,k,w⟩
          exact (w.later k u).not_ge ((eq (v.shape w.bit).2).mp w.bit).2
        exact .inl t
      exact .inl e
    obtain ⟨k,b,t,_,w,_⟩ := d (v.shape u).2 u z
    exact .inl (t.trans_le w.1.le)
  rintro (e|⟨rfl,e|⟨rfl,m⟩⟩)
  · intro j b _ y _
    exact ⟨q,h,(r.last y).trans_lt e,l,⟨.self p,le_rfl⟩,fun z => e.not_ge (r.last z)⟩
  · intro j b _ y t
    refine ⟨i,h,?_,l,⟨.self p,le_rfl⟩,fun z => e.not_ge (r.recAt.top z)⟩
    rcases (r.last y).eq_or_lt with rfl|k
    · exact (t ⟨.self (v.shape y).1,(r.recAt.top y).trans e.le⟩).elim
    exact k
  rw [first_alone v r m]
  exact Dom.refl _ _

open OmegaY.Normalization.Scale.Table in
/-- 在临时前缀末尾，临界列确为某个唯一整数的原生列。 -/
theorem critical_exists {s : Expr} (w : 0 < len s) (l : f < len s) (y : code s h q f)
    (stay : ∀ i, f < i → i < len s → (code s).BelowCol f i) :
    ∃! m, col (code (snoc s w m)) (len s) = single (code s) q h := by
  let v := single_fits (Table.loc y) ((Table.lt y).trans l)
  obtain ⟨m,e⟩ := repr_last w _ rfl (put_same v) (single_ordered (code_order s) l y stay)
  refine ⟨m,?_,?_⟩
  · dsimp only
    rw [← e]
    exact column_eq fun _ _ => put_last v
  intro n t
  apply snoc_injective w
  rw [← e]
  apply column_ext ((snoc_pre w n).trans (put_same v).symm) (by simp) rfl
  intro b i
  rw [put_last]
  exact iff_of_eq (congrFun (congrFun t b) i)

variable {s : Expr} {w : 0 < len s} {m n : ℕ}

theorem snoc_le : Dom (col (code (snoc s w n)) (len s))
    (col (code (snoc s w m)) (len s)) (len s) ↔ n ≤ m := by
  refine ⟨fun d => le_of_not_gt (fun e => (snoc_strict w e).not_ge d),?_⟩
  rintro (e : n ≤ m)
  rcases e.eq_or_lt with rfl|e
  · exact Dom.refl _ _
  exact (snoc_strict w e).1

/-- `snoc s w n` 的实数位为 `n+1`。同时给出两侧弱号，故也判定平手。 -/
theorem critical_compare (t : col (code (snoc s w m)) (len s) = single (code s) q h)
    (p : Loc (code s) q h) (l : q < len s)
    (r : First (col (code (snoc s w n)) (len s)) i g) :
    let U := col (code (snoc s w n)) (len s)
    (n ≤ m ↔ i < q ∨ i = q ∧ (g < h ∨ g = h ∧ ¬ More U i)) ∧
    (m ≤ n ↔ q < i ∨ q = i ∧ h ≤ g) := by
  have v := (snoc_pre w n).fits le_rfl ((code (snoc s w n)).fits (len s))
  dsimp only
  rw [← snoc_le (w := w) (n := n),← snoc_le (w := w) (n := m),t]
  exact ⟨dom_single v r p l,single_dom v r p l⟩

end R5Z.OY
