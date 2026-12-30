import R5BeyondStrict
/-! 两侧独立判据，包括新增的末 8、末 9 及跌落读取器。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global.Layers.Beyond
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index Roof pack Occupied)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window low Can)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY massY massB)
open R5Series.Figure.Gate.Zero (Clean Fits add)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank chambers)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K j r n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
open Higher (M Hit)
open Figure.Gate.Fall (Shape)
open Figure.Gate.Fall.Side (weak ordinary)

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
  rw [Remain,RemainB,← left,← right e]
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

theorem high_outer (h : Shape K false p) : Power.high K ≤ p.1 := by
  cases h with
  | good a => exact (Figure.Gate.Piece.good a).band.low
  | port a b c d =>
    have v := (Figure.Gate.occupy a b c.short.1 d).1;exact v.header.symm.trans_le (Figure.Gate.pre_le _ _)
  | power a b c =>
    obtain ⟨e,_,m,_⟩ := Figure.Gate.Zero.point a b.short.1 c
    have u := (Figure.Gate.Piece.good (a.good.pre a.wide)).band
    exact u.low.trans ((Figure.Gate.lt u.rank e).mpr m).le
  | four a b c d =>
    have v := (Figure.Gate.Fall.marked a b c.short d).limit.matched.2
    exact v.header.symm.trans_le (Figure.Gate.pre_le _ _)
  | lower a b c d u l =>
    have v := Figure.Gate.Fall.marked a b c.short d
    obtain ⟨e,_,m,_⟩ := Figure.Gate.Fall.point v.limit v.short.2.2 u.short.1 l
    have z := v.limit.matched.1
    exact (z.header.symm.trans_le (Figure.Gate.pre_le _ _)).trans ((Figure.Gate.lt z.rank e).mpr m).le

theorem miss_outer (a : Window K s.val.val) : R5Translator.falls.toOrdinary s.val.val ≠ some f := by
  intro e
  obtain ⟨k,v⟩ := (Figure.Gate.Fall.graph _ _).mp e
  obtain rfl : k = K := v.outer.tier.1.symm.trans (Power.tier a)
  exact a.2.2.not_ge (high_outer v)

theorem edge_hit (q : ℕ → Data) (h : ∀ k, Local k (q k)) (lt : (q K).1 < limit K)
    (a : Window (K+1) s.val.val) (e : rho s = R x) :
    Hit (lift (point q h)) (raw s x) ↔ unplace x.val.val = (q K).2 := by
  constructor
  · intro d
    obtain ⟨k,p,u,l,m⟩ := (fwd (point q h)).mp d
    have j := (transfer ((point q h).sound m) l).2.1
    change Window (k+1) (send k p).1 at j
    rw [← u] at j
    obtain rfl : k = K := Nat.succ.inj (Level.same_K a j)
    change (if p.1 = (q k).1 then some (q k).2 else none) = some p.2 at m
    split at m
    · change raw s x = send k p at u;change unplace (raw s x).2 = _;rw [u,send,Level.recover];exact (Option.some.inj m).symm
    contradiction
  intro u
  obtain ⟨_,_,m,l⟩ := Level.paired a e
  have z : x.val.val = (send K (q K)).2 := by rw [m,← l,u];rfl
  have b := (transfer (h K) lt).1
  have t := ((show EqualRank s.val.val x.val.val from ⟨s,x,rfl,rfl,e⟩).identify b).mpr z
  exact (fwd _).mpr ⟨K,q K,Prod.ext t z,lt,if_pos rfl⟩

theorem edge_iff (a : Window (K+1) s.val.val) (e : rho s = R x) :
    Hit edges (raw s x) ↔ index s = M K ∨ index s = N K := by
  obtain ⟨y,b,_,u⟩ := Level.paired a e
  have v : (eightAt K).1 < limit K := .cons (.cons (.rel (by decide : 2 < 3)))
  have t : (nineAt K).1 < limit K := .cons (.cons (.rel (by decide : 2 < 3)))
  have r (z : Cut) : y.val.val = z.val.val ↔ index s = R z := by
    rw [← show R y = index s from b]
    exact ⟨fun h => congrArg R (Subtype.ext (Subtype.ext h)),fun h => by rw [Figure.Gate.Anchor.eq_rank h]⟩
  have h : Hit edges (raw s x) ↔ unplace x.val.val = (eightAt K).2 ∨ unplace x.val.val = (nineAt K).2 :=
    (Translation.merge_iff _ _ _ _).trans (or_congr (edge_hit _ _ v a e) (edge_hit _ _ t a e))
  rw [h,u,eight_raw,nine_raw];exact or_congr (r _) (r _)

theorem inner_iff (a : Window (K+1) s.val.val) (e : rho s = R x) (l : 0 < index s) :
    Hit (lift reader) (raw s x) ↔ index s < M K ∧ (weak.inner K (changeY K s.val.val)).isSome := by
  constructor
  · intro d
    obtain ⟨k,p,h,_,m⟩ := (fwd reader).mp d
    change raw s x = send k p at h
    have b := (graphY.mp m).short
    have u := Higher.raised b
    rw [← h] at u
    obtain rfl : k = K := Nat.succ.inj (Level.same_K a u.2.1)
    refine ⟨(Higher.index_at a h b).2,?_⟩
    change (weak.inner k (changeY k (raw s x).1)).isSome
    rw [u.2.2.1,Figure.Gate.Fall.weak_success b];exact graphY.mp m
  rintro ⟨d,t⟩
  obtain ⟨b,u⟩ := Higher.reduce a e l d
  exact (fwd reader).mpr ⟨K,_,u,Higher.short_lt b,graphY.mpr ((Figure.Gate.Fall.weak_success b).mp t)⟩

theorem extra_iff (a : Window (K+1) s.val.val) (e : rho s = R x) (l : 0 < index s) :
    extra.toOrdinary s.val.val = none ↔ index s ≠ M K ∧ index s ≠ N K ∧
      (index s < M K → weak.inner K (changeY K s.val.val) = none) := by
  have h : extra.toOrdinary s.val.val = none ↔ ¬ Hit extra (raw s x) := by
    refine ⟨fun d b => by change extra.toOrdinary s.val.val = some _ at b;rw [d] at b;contradiction,?_⟩
    intro n;by_contra m
    obtain ⟨y,u⟩ := Option.ne_none_iff_exists'.mp m
    have t := ((extra.sound u).identify (show EqualRank s.val.val x.val.val from ⟨_,_,rfl,rfl,e⟩)).mp rfl
    exact n (u.trans (congrArg some t))
  have b : Hit extra (raw s x) ↔ (index s = M K ∨ index s = N K) ∨
      (index s < M K ∧ (weak.inner K (changeY K s.val.val)).isSome) ∨ Hit R5Translator.falls (raw s x) :=
    (Translation.merge_iff _ _ _ _).trans (or_congr (edge_iff a e)
      ((Translation.merge_iff _ _ _ _).trans (or_congr (inner_iff a e l) Iff.rfl)))
  have r : ¬ Hit R5Translator.falls (raw s x) := miss_outer a
  rw [h,b];simp only [r,or_false,not_or,not_and,Option.not_isSome_iff_eq_none];tauto

theorem remaining (a : Window (K+1) s.val.val) : Remain s.val.val ↔
    Closure.Core s.val.val ∧ Closure.Residual (index s) ∧ Higher.Five K * scale ≤ index s ∧
    index s < Level.root (K+1) ∧ index s ≠ M K ∧ index s ≠ N K ∧ (index s < M K →
      Higher.Miss K (changeY K s.val.val) ∧ weak.inner K (changeY K s.val.val) = none) := by
  rw [Remain,← left,gap a]
  have e := (R5HighIntegrate.rank R5WEquality.iso s).symm
  constructor
  · rintro ⟨⟨b,c,d,h,r⟩,m⟩
    obtain ⟨j,k,t⟩ := (extra_iff a e (zero_lt_one.trans c.1)).mp m
    exact ⟨b,c,d,h,j,k,fun l => ⟨r l,t l⟩⟩
  rintro ⟨b,c,d,h,j,k,t⟩
  exact ⟨⟨b,c,d,h,fun l => (t l).1⟩,(extra_iff a e (zero_lt_one.trans c.1)).mpr ⟨j,k,fun l => (t l).2⟩⟩

theorem remainingB (a : Window (K+1) s.val.val) (e : rho s = R x) : RemainB x.val.val ↔
    Closure.Core s.val.val ∧ Closure.Residual (index s) ∧ Higher.Five K * scale ≤ index s ∧
    index s < Level.root (K+1) ∧ index s ≠ M K ∧ index s ≠ N K ∧ (index s < M K →
      Higher.MissB K (unplace x.val.val) ∧ ordinary.inner K (unplace x.val.val) = none) := by
  rw [← remain_iff e,remaining a];apply and_congr_right;intro _;apply and_congr_right;intro c
  iterate 4 apply and_congr_right;intro _
  apply forall_congr';intro u
  have f := zero_lt_one.trans c.1
  have d := (Higher.reduce a e f u).1
  refine and_congr (Higher.missB a e f u) ?_
  have h := (Figure.Gate.Fall.weak_success d).trans (Figure.Gate.Fall.ordinary_success d).symm
  have h' := h.not
  simp only [Option.not_isSome_iff_eq_none] at h';exact h'

end R5Global.Layers.Beyond
