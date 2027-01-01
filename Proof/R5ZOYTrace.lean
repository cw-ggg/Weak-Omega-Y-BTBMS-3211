import R5ZOYPath
import R5ZOYFees

/-! §9.1 同表上的实父字与反列序完全等价。 -/
namespace R5Z.OY
open OmegaY.Normalization.Scale
variable {A : Table} {x y n i j q : ℕ} {b h g : Addr} {U V : Column}
  {ok : Addr → Prop} {X Y : List ℕ}

def screen (ok : Addr → Prop) (U : Column) : Column := fun h i => ok h ∧ U h i

/-- 在留下的真实行里先取最晚父，再在该父上取最低行。 -/
structure Head (U : Column) (ok : Addr → Prop) (n i : ℕ) (h : Addr) : Prop where
  lt : i < n
  allow : ok h
  bit : U h i
  last : ∀ ⦃j g⦄, j < n → ok g → U g j → j ≤ i
  least : ∀ ⦃g⦄, ok g → U g i → h ≤ g

inductive Trace (U : Column) (n : ℕ) : (Addr → Prop) → List ℕ → Prop where
  | nil {ok : Addr → Prop} (empty : ∀ ⦃i h⦄, i < n → ok h → ¬ U h i) : Trace U n ok []
  | cons {ok : Addr → Prop} {i : ℕ} {h : Addr} {X : List ℕ} (first : Head U ok n i h)
      (rest : Trace U n (fun g => ok g ∧ h < g) X) : Trace U n ok (i :: X)

theorem Head.first (v : Fits A x U) (p : Head U ok n i h) (z : x ≤ n) :
    Pays U h i ∧ ∀ ⦃j g⦄, ok g → Pays U g j → h ≤ g := by
  have pay : Pays U h i := ⟨p.bit,fun ⦃_⦄ t => p.last ((v.shape t).2.trans_le z) p.allow t⟩
  refine ⟨pay,?_⟩
  intro j g t w
  by_contra! e
  have eq := le_antisymm (p.last ((v.shape w.1).2.trans_le z) t w.1) (payer_antitone v w pay e.le)
  exact e.not_ge (p.least t (eq ▸ w.1))

theorem head_exists (v : Fits A x U) (p : ∃ i, i < n ∧ ∃ h, ok h ∧ U h i) :
    ∃ i h, Head U ok n i h := by
  obtain ⟨i,l,⟨h,t,w⟩,d⟩ := last_on p
  have f : Set.Finite {g | ok g ∧ U g i} := v.finite.subset fun _ e => ⟨_,e.2⟩
  obtain ⟨g,⟨c,y⟩,m⟩ := max_on (α := OrderDual Addr) (s := {g | ok g ∧ U g i}) f ⟨h,t,w⟩
  exact ⟨i,g,l,c,y,fun ⦃_ _⦄ z u a => d _ z ⟨_,u,a⟩,fun ⦃_⦄ z u => m _ ⟨z,u⟩⟩

theorem trace_exists (v : Fits A x U) (ok : Addr → Prop) (n : ℕ) : ∃ X, Trace U n ok X := by
  classical
  suffices ∀ F : Finset Addr, (∀ i h, i < n → ok h → U h i → h ∈ F) → ∃ X, Trace U n ok X from
    this v.finite.toFinset fun _ _ _ _ t => v.finite.mem_toFinset.mpr ⟨_,t⟩
  intro F
  induction F using Finset.strongInductionOn generalizing ok with
  | _ F ih =>
    intro cover
    by_cases e : ∃ i, i < n ∧ ∃ h, ok h ∧ U h i
    · obtain ⟨i,h,p⟩ := head_exists v e
      obtain ⟨X,w⟩ := ih (F.erase h) (Finset.erase_ssubset (cover _ _ p.lt p.allow p.bit))
        (fun g => ok g ∧ h < g) (fun i g l b t =>
          Finset.mem_erase.mpr ⟨b.2.ne',cover i g l b.1 t⟩)
      exact ⟨i :: X,.cons p w⟩
    exact ⟨[],.nil fun ⦃_ _⦄ l b t => e ⟨_,l,_,b,t⟩⟩

theorem Head.same (v : Fits A x U) (w : Fits A y V)
    (p : Head U ok n i h) (q : Head V ok n i g) : h = g := by
  rcases le_total h g with z|z
  · exact le_antisymm z (q.least p.allow (w.lower q.bit (v.shape p.bit).1 z))
  exact le_antisymm (p.least q.allow (v.lower p.bit (w.shape q.bit).1 z)) z

theorem Head.diff (v : Fits A x U) (w : Fits A y V)
    (p : Head U ok n i h) (q : Head V ok n i h)
    (l : j < n) (t : screen ok U g j) (e : ¬ screen ok V g j) : h < g := by
  refine lt_of_not_ge fun m => e ⟨t.1,?_⟩
  rcases (p.last l t.1 t.2).eq_or_lt with rfl|z
  · exact w.lower q.bit (v.shape t.2).1 m
  exact (w.branch q.bit z m).mpr ((v.branch p.bit z m).mp t.2)

theorem Head.strip (v : Fits A x U) (w : Fits A y V)
    (p : Head U ok n i h) (q : Head V ok n i h) :
    let tail := fun g => ok g ∧ h < g
    Dom (screen ok U) (screen ok V) n ↔ Dom (screen tail U) (screen tail V) n := by
  dsimp only
  constructor
  · rintro d j g l ⟨⟨t,b⟩,a⟩ e
    obtain ⟨k,u,r,s,z,f⟩ := d l ⟨t,a⟩ (fun c => e ⟨⟨t,b⟩,c.2⟩)
    exact ⟨k,u,r,s,⟨⟨z.1,q.diff w v p s z f⟩,z.2⟩,fun c => f ⟨z.1,c.2⟩⟩
  intro d j g l t e
  obtain ⟨k,u,r,s,z,f⟩ := d l ⟨⟨t.1,p.diff v w q l t e⟩,t.2⟩ (fun c => e ⟨t.1,c.2⟩)
  exact ⟨k,u,r,s,⟨z.1.1,z.2⟩,fun c => f ⟨z.1,c.2⟩⟩

theorem trace_order (v : Fits A x U) (w : Fits A y V)
    (p : Trace U n ok X) (q : Trace V n ok Y) :
    Dom (screen ok U) (screen ok V) n ↔ X ≤ Y := by
  induction p generalizing Y with
  | nil e =>
    exact ⟨fun _ => le_of_not_gt (List.not_lt_nil _),fun _ ⦃_ _⦄ l t _ => (e l t.1 t.2).elim⟩
  | @cons ok i h X p _ ih =>
    cases q with
    | nil e =>
      constructor
      · intro d
        obtain ⟨k,g,_,l,t,_⟩ := d p.lt ⟨p.allow,p.bit⟩ (fun t => e p.lt t.1 t.2)
        exact (e l t.1 t.2).elim
      intro d
      exact ((List.nil_lt_cons i X).not_ge d).elim
    | @cons _ j g Y q u =>
      rw [consLe]
      rcases lt_trichotomy i j with z|rfl|z
      · refine ⟨fun _ => .inl z,?_⟩
        intro _ k b l t _
        exact ⟨j,g,(p.last l t.1 t.2).trans_lt z,q.lt,⟨q.allow,q.bit⟩,
          fun y => z.not_ge (p.last q.lt y.1 y.2)⟩
      · obtain rfl := p.same v w q
        have eq := p.strip v w q
        dsimp only at eq
        rw [eq,ih u]
        simp
      constructor
      · intro d
        obtain ⟨k,b,e,l,t,_⟩ := d p.lt ⟨p.allow,p.bit⟩ (fun t => z.not_ge (q.last p.lt t.1 t.2))
        exact (z.not_ge (e.le.trans (q.last l t.1 t.2))).elim
      rintro (e|⟨e,_⟩)
      · exact (z.not_gt e).elim
      exact (z.ne' e).elim

theorem trace_unique (v : Fits A x U) : ∃! X, Trace U n ok X := by
  obtain ⟨X,t⟩ := trace_exists v ok n
  exact ⟨X,t,fun Y u => le_antisymm ((trace_order v v u t).mp (Dom.refl _ _))
    ((trace_order v v t u).mp (Dom.refl _ _))⟩

/-- 当 `n` 以后均无选中的行时，在 `n` 截断与保留全表给出的逐行付款父字相同。 -/
theorem Trace.widen (p : Trace U n ok X) (l : n ≤ x)
    (z : ∀ ⦃k h⦄, ok h → U h k → k < n) : Trace U x ok X := by
  induction p with
  | nil e => exact .nil fun ⦃_ _⦄ _ t w => e (z t w) t w
  | cons p _ ih =>
    exact .cons ⟨p.lt.trans_le l,p.allow,p.bit,fun ⦃_ _⦄ _ t w => p.last (z t w) t w,p.least⟩
      (ih (fun ⦃_ _⦄ e w => z e.1 w))

/-- 最后发送者的整个实父余字是新列换父后余字的弱上界。 -/
theorem turn_bound (o : A.Ordered) (qbit : A b q x) (l : i < q)
    (p : Next (col A x) b i) :
    ∃ u X Y, Path A b q u ∧ Next (col A u) b i ∧
      Trace (col A x) x (b < ·) X ∧ Trace (col A u) u (b < ·) Y ∧ X ≤ Y := by
  obtain ⟨u,t,r,s,d⟩ := turn_path o qbit l p
  obtain ⟨X,v⟩ := trace_exists (A.fits x) (b < ·) u
  obtain ⟨Y,w⟩ := trace_exists (A.fits u) (b < ·) u
  obtain ⟨h,_,e⟩ := r.1
  refine ⟨u,X,Y,t,r,?_,w,(trace_order (A.fits x) (A.fits u) v w).mp d⟩
  exact v.widen (by
    clear d v w e r s
    induction t with
    | refl => exact (Table.lt qbit).le
    | tail _ step ih =>
      obtain ⟨_,_,c⟩ := step.1
      exact (Table.lt c).le.trans ih) (fun ⦃_ _⦄ z c => (p.2 z c).trans_lt (Table.lt e))

end R5Z.OY
