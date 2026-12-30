import R5SeriesFigureZeroPartition

/-! 递归内部指标。只用原有主项、单出口、同根幂式及局部加法。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Series.Figure.Gate.Zero
open R5Translator (EqualRank)
open R5PointAnchor (child code)
open R5WReselectReview (Cut)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open Nest (Matched Block)
open R5TriProbe (R)
open Ordinal
open scoped Ordinal
variable {K k j i r : ℕ} {p q s : Data}

inductive Form (K : ℕ) : Data → Prop
  | base {p : Data} (a : Piece K true p) (c : Clean p.1) : Form K p
  | port {j r : ℕ} {p q : Data} (a : Roof K j r p) (g : 0 < r) (d : Form K q)
      (l : q.2 < p.2) : Form K (pack j r p q)
  | power {j : ℕ} {p q : Data} (a : Roof K j 0 p) (d : Form K q)
      (l : q.2 < p.2) : Form K (pack j 0 p q)
  | plus {p q : Data} (a : Form K p) (b : Form K q) (f : Fits p q) : Form K (add p q)

theorem Form.short (a : Form K p) : Short K p := by
  induction a with
  | base d _ => exact d.short
  | port a g _ l ih =>
    obtain ⟨m,w⟩ := occupy a g ih.1 l
    exact ⟨.matched m,w.trans (All.double a.good).below⟩
  | power a _ l ih =>
    obtain ⟨m,w⟩ := raised a ih.1 l
    exact small a m w
  | plus _ _ f i k => exact sum i k f

theorem pure (h : Short K p) (g : Nest.Local K p) : Clean p.1 := by
  obtain ⟨v,z,rfl,d⟩ := g;exact (clean_iff h).mpr d.linked

theorem fixed_clean (h : Short K p) (g : Matched K p) : Clean p.1 := pure h g.localRank

theorem Form.good (g : Good K p) : Form K p := .base (.good g) (fixed_clean (short_good g) (level g))

theorem Form.one (K : ℕ) : Form K (unit K) := .base .unit (by simp [unit,Clean])

theorem raised_clean (a : Roof K j 0 p) (d : Index K q) (h : q.2 < p.2) : Clean (pack j 0 p q).1 := by
  obtain ⟨y,x,rfl,_⟩ := a.good
  obtain ⟨u,t,rfl,b⟩ := d
  obtain ⟨w,z,e,f,g,l⟩ := power a (v:=u) (z:=t) ⟨_,_,rfl,b⟩ ((Nest.rank_lt _ _).mpr h)
  rw [e]
  apply (principal_iff (small a f ((Nest.rank_lt _ _).mp l))).mpr
  rw [g,R5Global.Power.power_eq (base a).2.2.fixed.fixed];exact isPrincipal_add_omega0_opow _

theorem from_port (a : Roof K j r p) (g : 0 < r) (d : Form K q) (l : q.2 < p.2) :
    Clean (pack j r p q).1 := fixed_clean (Form.port a g d l).short (occupy a g d.short.1 l).1

theorem Form.factor (d : Form K p) (h : ¬ Clean p.1) : ∃ q s, Form K q ∧ Form K s ∧ Fits q s ∧ p = add q s := by
  cases d with
  | base _ c => contradiction
  | port a g b l => exact (h (from_port a g b l)).elim
  | power a b l => exact (h (raised_clean a b.short.1 l)).elim
  | plus a b f => exact ⟨_,_,a,b,f,rfl⟩

theorem plus_unit (K : ℕ) (p : Data) : add p (unit K) = bump p := by
  simp [add,unit,bump,R5Global.plus,BTBMS.Scan.shift,BTBMS.Tree.map,BTBMS.Tree.cols,BTBMS.Tree.mapCols,
    BTBMS.Tree.mapCol]

theorem plus_bump (p q : Data) (h : 2 ≤ q.1.length) : add p (bump q) = bump (add p q) := by
  obtain ⟨_,⟨_⟩⟩ := q
  simp [add,bump,R5Global.plus,BTBMS.Scan.shift,BTBMS.Tree.map,BTBMS.Tree.cols,
      BTBMS.Scan.treeMapCols_eq_map,BTBMS.Tree.mapCol,List.drop_append_of_le_length h]

theorem real (a : Short K p) : ∃ v z, p = raw v z ∧ Short K (raw v z) := by
  obtain ⟨⟨v,z,rfl,g⟩,h⟩ := a;exact ⟨_,_,rfl,⟨_,_,rfl,g⟩,h⟩

theorem bump_rank {v u : GeneratedExpr} {z t : Cut} (e : bump (raw v z) = raw u t) :
    R t = Order.succ (R z) := by
  have d : code t = (code z).snoc .nil := by
    apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
    exact (congrArg cols e.symm).trans (bump_cols _)
  rw [R5PointAnchor.rank_last d,R5PointAnchor.code_inj (R5PointAnchor.drop _ d _)]

theorem Fits.more (a : Short K p) (b : Short K q) (h : Fits p q) : Fits p (bump q) := by
  obtain ⟨_,_,rfl,m⟩ := real a
  obtain ⟨_,_,rfl,n⟩ := real b
  obtain ⟨_,_,e,t⟩ := real n.bump
  have v := (isSuccLimit_mul_right m.1.info.1 isSuccLimit_omega0).succ_lt ((below m h.1 n.1).mpr h.2)
  rw [e];exact ⟨h.1,(below m h.1 t.1).mp ((bump_rank e).trans_lt v)⟩

theorem fits_unit (a : Short K p) (c : Clean p.1) : Fits p (unit K) := by
  obtain ⟨v,z,rfl,m⟩ := real a
  obtain ⟨u,t,e,n⟩ := real (short_unit K)
  obtain ⟨x,k,d⟩ := unit_value K
  have eq : x = t := Subtype.ext (Subtype.ext (k.symm.trans (congrArg Prod.snd e)))
  have w : 1 ≤ R z := by
    rw [← zero_add (1 : Ordinal.{0}),← Order.succ_eq_add_one];exact Order.succ_le_iff.mpr m.1.info.1
  have l : R z < R z * ω := by simpa using (isNormal_mul_right m.1.info.1).strictMono one_lt_omega0
  rw [e];exact ⟨c,(below m c n.1).mp ((eq ▸ d : R t = 1).trans_lt (w.trans_lt l))⟩

theorem bump_clean (d : Form K p) (h : Clean p.1) : Form K (Gate.bump p) := by
  rw [← plus_unit K];exact .plus d (.one K) (fits_unit d.short h)

theorem Form.bump (d : Form K p) : Form K (Gate.bump p) := by
  induction d with
  | base a c => exact bump_clean (.base a c) c
  | port a g d l _ => exact bump_clean (.port a g d l) (from_port a g d l)
  | power a d l _ => exact bump_clean (.power a d l) (raised_clean a d.short.1 l)
  | plus b c f _ ih =>
    rw [← plus_bump _ _ (lower c.short).1.le]
    exact .plus b ih (f.more b.short c.short)

theorem seed (a : Piece K true p) : Form K p := by
  generalize m : true = δ at a
  induction a with
  | good g => exact .good g
  | unit => exact .one _
  | block b => exact .base (.block b) (pure (short_block b) b.inner)
  | succ _ ih => exact (ih rfl).bump
  | port a g _ l ih => exact .port a g (ih rfl) l

end R5Series.Figure.Gate.Zero
