import R5ZHZYTraceGround

/-! 由逐切正规输出的公式构造极限图公式。量化实切，空位无须填补。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZHZYTrace
open OmegaY.PTO.Gap Thin Reduct Function HeadClock R5HighFuse R4Forest
open OneY.PairPTO.ACA.Second
variable {U E : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {r : ℕ}
  {T : Tab H r} {f : Rules r} {z : Old V} [LinearOrder E]
  {P : E → Num V → Old V → Prop} {d : E → Num V → Old V}

/-- 三个公式按顺序检验起点、其后的实切、当前切在给定序偶处的位。
起点可以随待查序偶而变化，切的编码只须在所查极限之前有效。 -/
structure Window (T : Tab H r) (P : E → Num V → Old V → Prop) (t : E) where
  n : ℕ
  s : Vec V n
  code : Set.Iio t → Old V
  start : Form 1 r (n+2)
  later : Form 1 r (n+3)
  cell : Form 1 r (n+3)
  first : ∀ w x, start.holds (All V) (spread T) (Fin.cons x (Fin.cons w s)) ↔
    ∃ e, code e = x
  after : ∀ w e y, later.holds (All V) (spread T) (Fin.cons y (Fin.cons (code e) (Fin.cons w s))) ↔
    ∃ g, e ≤ g ∧ code g = y
  bit : ∀ w e g, e ≤ g → (cell.holds (All V) (spread T)
    (Fin.cons (code g) (Fin.cons (code e) (Fin.cons w s))) ↔ Pairs H (P g.val) w)

def Panels (T : Tab H r) (P : E → Num V → Old V → Prop) :=
  ∀ t, Nonempty (Set.Iio t) → (∀ g, g < t → ∃ u, g < u ∧ u < t) → Nonempty (Window T P t)

namespace Window
variable {t : E} (W : Window T P t)

def stable : Form 1 r (W.n+1) :=
  .ex (.and W.start (.neg (.ex (.and W.later (.neg W.cell)))))

theorem stable_iff (w : Old V) : W.stable.holds (All V) (spread T) (Fin.cons w W.s) ↔
    ∃ e : Set.Iio t, ∀ g : Set.Iio t, e ≤ g → Pairs H (P g.val) w := by
  change (∃ x, True ∧ W.start.holds (All V) (spread T) (Fin.cons x (Fin.cons w W.s)) ∧
    ¬∃ y, True ∧ W.later.holds (All V) (spread T) (Fin.cons y (Fin.cons x (Fin.cons w W.s))) ∧
      ¬ W.cell.holds (All V) (spread T) (Fin.cons y (Fin.cons x (Fin.cons w W.s)))) ↔ _
  constructor
  · rintro ⟨x,_,h,k⟩
    obtain ⟨e,rfl⟩ := (W.first w x).mp h
    exact ⟨e,fun g l => (W.bit w e g l).mp (Classical.byContradiction fun no =>
      k ⟨_,trivial,(W.after w e _).mpr ⟨g,l,rfl⟩,no⟩)⟩
  rintro ⟨e,h⟩
  refine ⟨_,trivial,(W.first w _).mpr ⟨e,rfl⟩,?_⟩
  rintro ⟨y,_,a,b⟩
  obtain ⟨g,l,rfl⟩ := (W.after w e y).mp a
  exact b ((W.bit w e g l).mpr (h g l))

include W in
theorem expressed (eq : ∀ e n y, d e n = y ↔ P e n y) :
    Expressed T (Pairs H (Fusion.Graph (fun g : Set.Iio t => d g.val))) := by
  refine ⟨_,W.stable,W.s,fun w => (W.stable_iff w).trans ?_⟩
  constructor
  · rintro ⟨e,b⟩
    obtain ⟨i,y,p,_⟩ := b e le_rfl
    refine ⟨i,y,p,e,fun g l => ?_⟩
    obtain ⟨j,x,q,v⟩ := b g l
    obtain ⟨k,rfl⟩ := p.injective q
    obtain rfl := OldInduction.old_inj H k
    exact (eq _ _ _).mpr v
  rintro ⟨i,y,p,e,a⟩
  exact ⟨e,fun g l => ⟨i,y,p,(eq _ _ _).mp (a g l)⟩⟩
end Window

theorem Run.closed (run : Run f z T) (m : Panels T P) (eq : ∀ e n y, d e n = y ↔ P e n y) :
    R5WDescent.ClosedAtLimits H d := by
  intro t ne many _ v read
  obtain ⟨w⟩ := m t ne many
  exact run.graph (w.expressed eq) (fun i y =>
    ⟨Fusion.graph_unique (read i),fun h => h ▸ read i⟩)
end R5ZHZYTrace
