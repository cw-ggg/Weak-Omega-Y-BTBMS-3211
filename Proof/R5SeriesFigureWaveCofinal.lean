import R5SeriesFigureWaveFamily

/-! 每一对相邻迭代点之间的塔式族严格递增，并且在整段中共尾。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Series.Figure.Gate.Wave
open Fall (Mark four marked tower raise whole Step)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5PointAnchor (child code)
open Ordinal
open scoped Ordinal
variable {K j r n m : ℕ} {p q s t : Data} {v y : GeneratedExpr} {z x w u : Cut}

theorem advance (a : Step K v z y x) (i : ℕ) (l : (child x i).val.val < t.2) (h : t.2 = w.val.val)
    (d : t.2 < x.val.val) : (child x (i+1)).val.val < (whole (raw v z) t).2 := by
  rw [h] at l d
  obtain ⟨k,e,b,_⟩ := a.ordinary ((Nest.rank_lt _ _).mpr d)
  change _ < Fall.powerB z.val.val t.2
  rw [h,e,← Nest.rank_lt,R5PointAnchor.double_step a.col a.base.fixed.ready,b]
  exact (isNormal_mul_right ((root_positive _).trans a.base.upper)).strictMono
    ((isNormal_opow one_lt_omega0).strictMono ((Nest.rank_lt _ _).mpr l))

theorem dominates (a : Step K v z y x) (f : Fall.Floor K (raw v z)) (m : ℕ)
    (h : ∀ i, Short K (tower K (raw v z) i) ∧ (tower K (raw v z) i).2 < x.val.val) :
    (child x m).val.val < (Fall.sample K (raw v z) m).2 := by
  induction m with
  | zero =>
    rw [R5PointAnchor.double_zero a.col a.base.fixed.ready]
    exact (Fall.raised f (h 0).1.1 (by rw [a.eq];exact (h 0).2)).2.1
  | succ i ih =>
    obtain ⟨_,w,e,_⟩ := (h (i+1)).1.1
    exact advance (t:=tower K (raw v z) (i+1)) a i ih (congrArg Prod.snd e) (h (i+1)).2

theorem monotone (a : Step K v z y x) (l : s.2 < t.2) (h : t.2 = w.val.val) (g : s.2 = u.val.val)
    (d : t.2 < x.val.val) : (whole (raw v z) s).2 < (whole (raw v z) t).2 := by
  rw [g,h] at l;rw [h] at d
  obtain ⟨k,e,b,_⟩ := a.ordinary ((Nest.rank_lt _ _).mpr d)
  obtain ⟨i,f,c,_⟩ := a.ordinary ((Nest.rank_lt _ _).mpr (l.trans d))
  change Fall.powerB z.val.val s.2 < Fall.powerB z.val.val t.2
  rw [g,h,f,e,← Nest.rank_lt,b,c]
  exact (isNormal_mul_right ((root_positive _).trans a.base.upper)).strictMono
    ((isNormal_opow one_lt_omega0).strictMono ((Nest.rank_lt _ _).mpr l))

theorem increasing (a : Step K v z y x) (f : Fall.Floor K (raw v z))
    (h : ∀ i, Short K (tower K (raw v z) i) ∧ (tower K (raw v z) i).2 < x.val.val) :
    StrictMono (fun i => (Fall.sample K (raw v z) i).2) := by
  have d (i : ℕ) : (tower K (raw v z) i).2 < (tower K (raw v z) (i+1)).2 := by
    induction i with
    | zero =>
      have g := dominates a f 0 h
      rw [R5PointAnchor.double_zero a.col a.base.fixed.ready] at g
      apply lt_of_le_of_lt _ g
      obtain ⟨t,k,c⟩ := unit_value K
      change (unit K).2 ≤ z.val.val
      rw [k];apply le_of_not_gt;intro l
      have m := (Nest.rank_lt _ _).mpr l
      rw [c,← zero_add (1 : Ordinal.{0}),← Order.succ_eq_add_one] at m
      exact m.not_ge (Order.succ_le_iff.mpr ((root_positive _).trans a.base.upper))
    | succ i ih =>
      obtain ⟨_,_,e,_⟩ := (h i).1.1
      obtain ⟨_,_,k,_⟩ := (h (i+1)).1.1
      exact monotone a ih (congrArg Prod.snd k) (congrArg Prod.snd e) (h (i+1)).2
  exact strictMono_nat_of_lt_succ fun i => d (i+1)

theorem climb (a : Fall.Floor K s)
    (h : ∀ i, Short K (tower K s i) ∧ (tower K s i).2 < (four s).2) :
    StrictMono (fun i => (Fall.sample K s i).2) ∧
    ∀ w : Cut, w.val.val < (four s).2 → ∃ i, w.val.val < (Fall.sample K s i).2 := by
  obtain ⟨v,z,y,x,rfl,e,k⟩ := a.step
  rw [e] at h ⊢
  refine ⟨increasing k a h,?_⟩
  intro w l
  obtain ⟨n,d⟩ := R5PointAnchor.cofinal ((Nest.rank_lt _ _).mpr l)
  have g : w.val.val ≤ (child x n).val.val := le_of_not_gt fun v => d.not_gt ((Nest.rank_lt _ _).mpr v)
  exact ⟨_,g.trans_lt (dominates k a n h)⟩

theorem series (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2) (n : ℕ) :
    let s := pack j r p q
    let f := Fall.sample K (row s (n+1))
    (∀ i, Added (f i)) ∧ StrictMono (fun i => (f i).2) ∧
    ∀ w : Cut, w.val.val < (row s (n+2)).2 → ∃ i, w.val.val < (f i).2 := by
  refine ⟨fun i => (family a g d l n i).1,?_⟩
  rw [row_succ _ (n+1)]
  apply climb (floor (marked a g d.short l) _)
  intro i
  obtain ⟨z,h,_⟩ := build a g d l (n+1) i
  exact ⟨z.short,h⟩

end R5Series.Figure.Gate.Wave
