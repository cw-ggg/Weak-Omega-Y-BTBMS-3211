import R5EpsEmbed
/-! 缩小全域余类，窗口内只留 ε 极限。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Global.Layers.Eps.Global
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index unit pullB)
open R5Series.Figure.Gate.Fall (four raise powerB undoY unpower)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY massY massB)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal OneY.PairPTO
open scoped Ordinal
open Beyond (Inner up strip Check)
variable {K : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
variable {o v : Ordinal.{0}}
open Higher (Hit M)
open Beyond (N extra)
def Remain (w : List ℕ) := Left w ∧ extra.toOrdinary w = none

def RemainB (f : Forest) := Right f ∧ extra.toWeak f = none

instance (w : List ℕ) : Decidable (Remain w) := by unfold Remain;infer_instance
instance (f : Forest) : Decidable (RemainB f) := by unfold RemainB;infer_instance

variable (g : Translation)
theorem combined : Total (run (g.merge extra)) ↔
    ∀ s : GeneratedExpr, Remain s.val.val → ∃ x, g.toOrdinary s.val.val = some x := by
  rw [total]
  constructor
  · intro h s c
    obtain ⟨x,e⟩ := h s c.1
    rw [Translation.merge_iff,c.2] at e;exact ⟨x,e.resolve_right (by simp)⟩
  intro h s c
  cases e : extra.toOrdinary s.val.val with
  | none =>
    obtain ⟨x,z⟩ := h s ⟨c,e⟩
    exact ⟨_,(Translation.merge_iff _ _ _ _).mpr (.inl z)⟩
  | some x => exact ⟨_,(Translation.merge_iff _ _ _ _).mpr (.inr e)⟩

theorem combinedB : Total (run (g.merge extra)) ↔
    ∀ x : Cut, RemainB x.val.val → ∃ s, g.toWeak x.val.val = some s := by
  rw [totalB]
  have b (f w) : (g.merge extra).toWeak f = some w ↔
      g.toWeak f = some w ∨ extra.toWeak f = some w := by
    rw [← Translation.inverse,Translation.merge_iff,g.inverse,extra.inverse]
  constructor
  · intro h x c
    obtain ⟨s,e⟩ := h x c.1
    rw [b,c.2] at e;exact ⟨s,e.resolve_right (by simp)⟩
  intro h x c
  cases e : extra.toWeak x.val.val with
  | none =>
    obtain ⟨w,z⟩ := h x ⟨c,e⟩
    exact ⟨_,(b _ _).mpr (.inl z)⟩
  | some w => exact ⟨_,(b _ _).mpr (.inr e)⟩


theorem remain_iff (e : rho s = R x) : Remain s.val.val ↔ RemainB x.val.val := by
  rw [Remain,RemainB,agree e]
  apply and_congr_right;intro _
  have u : EqualRank s.val.val x.val.val := ⟨_,_,rfl,rfl,e⟩
  constructor
  · intro h;by_contra n
    obtain ⟨v,m⟩ := Option.ne_none_iff_exists'.mp n
    have t := (extra.inverse _ _).mpr m
    have d := ((extra.sound t).identify u).mpr rfl
    rw [d,h] at t;contradiction
  intro h;by_contra n
  obtain ⟨v,m⟩ := Option.ne_none_iff_exists'.mp n
  have d := ((extra.sound m).identify u).mp rfl
  have t := (extra.inverse _ _).mp m;rw [d,h] at t;contradiction


theorem indexed (b : Window K s.val.val) (l : 0 < index s) : ∃ y, Inner K (raw s y) ∧ R y = index s := by
  obtain ⟨t,y,k,d⟩ := Short.exists K l ((Level.bounded b).trans (Higher.aboveJ K))
  obtain ⟨c,m,_⟩ := Figure.Gate.Zero.slice d
  obtain rfl := identify c (Level.slice b) (m.trans k)
  exact ⟨_,(Beyond.inner d).mpr (k.trans_lt (Level.bounded b)),k⟩

theorem positive (b : Window K s.val.val) (h : Higher.Rest s.val.val) : 1 < index s := by
  have u : Power.Can s.val.val := by unfold Power.Can tag;rw [Power.tier b];exact b
  have w := Beyond.checked_rest h u
  have d : Check K s.val.val := by rw [← show tag s.val.val = K from Power.tier b];exact w
  have p := (Beyond.first b).mp d.2
  obtain ⟨y,a,r⟩ := indexed b p
  refine (Order.one_le_iff_ne_zero.mpr p.ne').lt_of_ne ?_
  intro e
  obtain ⟨z,f,j⟩ := Figure.Gate.unit_value K
  obtain rfl : z = y := Figure.Gate.Anchor.eq_rank (j.trans (e.trans r.symm))
  have m := (a.1.1.equal (Figure.Gate.short_unit K).1).mpr f.symm
  exact h.1.1.1.1.2.2 [1,K+4] m

theorem window (b : Window K s.val.val) : Left s.val.val ↔ Higher.Rest s.val.val ∧ Limit (index s) := by
  have u : Power.Can s.val.val := by unfold Power.Can tag;rw [Power.tier b];exact b
  rw [Left,← Higher.left,imp_iff_right u];apply and_congr_right;intro h
  have r := positive b h
  obtain ⟨_,d,k⟩ := indexed b (zero_lt_one.trans r)
  rw [limit_iff d (r.trans_eq k.symm),k]

theorem left_old (h : Left s.val.val) : Powers.Global.Left s.val.val := by
  have j := (Higher.left _).mpr h.1
  by_cases b : Power.Can s.val.val
  · have m := ((window b).mp h).2
    have u := Powers.Global.fix_residual m.1 m.2.1
    refine ⟨(Beyond.left _).mp ((Beyond.local_gap b).mpr ⟨j,u⟩),?_⟩
    intro _ i
    obtain ⟨t,y,_,_,r,_⟩ := Powers.cert i (tag s.val.val)
    have v : Powers.AtKey i (tag s.val.val) (R y) := ⟨_,congrArg Prod.snd r,rfl⟩
    rw [Powers.Global.span_index v b (zero_lt_one.trans m.1)]
    exact fun k => k.2.not_ge (m.2.2 _ k.1).le
  exact ⟨⟨h.1,fun t => (b t).elim⟩,fun t => (b t).elim⟩

theorem old_y (h : Remain s.val.val) : Powers.Global.Remain s.val.val := ⟨left_old h.1,h.2⟩

theorem old_b (h : RemainB x.val.val) : Powers.Global.RemainB x.val.val := by
  obtain ⟨t,rfl⟩ := R5WEquality.iso.surjective x
  have e := (R5HighIntegrate.rank R5WEquality.iso t).symm
  exact (Powers.Global.remain_iff e).mp (old_y ((remain_iff e).mpr h))

theorem remaining (b : Window K s.val.val) : Remain s.val.val ↔ Powers.Global.Remain s.val.val ∧ Limit (index s) := by
  refine ⟨fun h => ⟨old_y h,((window b).mp h.1).2⟩,fun h => ⟨(window b).mpr ?_,h.1.2⟩⟩
  exact ⟨(Higher.left _).mpr h.1.1.1.1,h.2⟩

theorem remainingB (b : Window K s.val.val) (e : rho s = R x) :
    RemainB x.val.val ↔ Powers.Global.RemainB x.val.val ∧ Limit (index s) := by
  rw [← remain_iff e,remaining b,← Powers.Global.remain_iff e]
theorem reject (a : Window (K+1) s.val.val) (e : rho s = R x) (m : Remain s.val.val) :
    ¬ Hit sums (raw s x) := by
  intro h
  have t := necessary _ (p:=raw s x) ((graph _ _ _).mp h) m.1
  exact Beyond.reject a e ((Powers.Global.remain.mp (old_y m)).1) (Beyond.base _ t)


theorem double_none (b : Window (K+1) s.val.val) (e : rho s = R x) (m : Remain s.val.val) :
    sums.toOrdinary s.val.val = none ∧ sums.toWeak x.val.val = none := by
  have bad := reject b e m
  have y : EqualRank s.val.val x.val.val := ⟨_,_,rfl,rfl,e⟩
  constructor
  · by_contra n
    obtain ⟨f,h⟩ := Option.ne_none_iff_exists'.mp n
    exact bad (h.trans (congrArg some (((sums.sound h).identify y).mp rfl)))
  by_contra n
  obtain ⟨v,h⟩ := Option.ne_none_iff_exists'.mp n
  have t := (sums.inverse _ _).mpr h
  exact bad (by change sums.toOrdinary s.val.val = some x.val.val;rw [← ((sums.sound t).identify y).mpr rfl];exact t)

end R5Global.Layers.Eps.Global
