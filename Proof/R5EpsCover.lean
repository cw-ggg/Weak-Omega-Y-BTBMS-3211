import R5EpsRemain
/-! 整套递归的局部覆盖与可判余类。 -/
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
open Ordinal
open OneY.PairPTO (epsilonAbove epsilonAbove_fixed epsilonAbove_le epsilonAbove_lt)
open scoped Ordinal
open Beyond (Inner up strip Check)
variable {K : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
open Higher (Hit M Five)
open Beyond (N extra large_core local_gap)
variable {a o v : Ordinal.{0}}

def Covered (K : ℕ) (o : Ordinal.{0}) := o < J K ∧ ∀ (s : GeneratedExpr) (x : Cut),
    Window K s.val.val → rho s = R x → index s = o → Range Beyond.source (raw s x)

def Full (K : ℕ) (o : Ordinal.{0}) := ∀ v, v < o → Covered K v

theorem covered_old (h : Powers.Global.Covered K o) : Covered K o :=
  ⟨h.1,fun _ _ w e z => inherit_range (h.2 _ _ w e z)⟩

theorem zero (K : ℕ) : Covered K 0 := covered_old (Powers.Global.local_cover (Powers.zero _))
theorem one (K : ℕ) : Covered K 1 := covered_old (Powers.Global.local_cover (Powers.one _))

theorem success (a : Window K s.val.val) (e : rho s = R x) (h : Covered K (index s)) :
    Higher.Success sums (raw s x) := pair _ (power _ (h.2 _ _ a e rfl))
theorem match_iff (a : Inner K (raw s x)) : Covered K (R x) ↔ Range Beyond.source (Beyond.up K (raw s x)) := by
  have l := (Beyond.inner a.1).mp a
  obtain ⟨b,v,_⟩ := Figure.Gate.Zero.slice a.1
  obtain ⟨y,d,r,_⟩ := Level.ordinary l
  have m : rho s = R y := a.1.1.info.2.trans r.symm
  have e : raw s y = Beyond.up K (raw s x) := Prod.ext rfl d
  rw [← e]
  have w := Exponents.win b (v.trans_lt l)
  refine ⟨fun h => h.2 _ _ w m v,fun h => ⟨l,?_⟩⟩
  intro t z u f k
  obtain rfl := Level.unique w u (v.trans k.symm)
  obtain rfl := Figure.Gate.Anchor.eq_rank (m.symm.trans f)
  exact h

theorem sum_left (a : Covered K o) (l : 0 < o) (c : IsPrincipal (· + ·) o)
    (b : Covered K v) (u : v < o * ω) : Covered K (o+v) := by
  rcases (show 0 ≤ v from zero_le).eq_or_lt with e|e
  · rw [← e,add_zero];exact a
  obtain ⟨s,x,rfl,d⟩ := Short.exists K l (a.1.trans (Higher.aboveJ K))
  obtain ⟨t,y,rfl,r⟩ := Short.exists K e (b.1.trans (Higher.aboveJ K))
  have i := (Beyond.inner d).mpr a.1;have j := (Beyond.inner r).mpr b.1
  have f := (Figure.Gate.Zero.principal_iff d).mpr c
  have m : Figure.Gate.Zero.Fits (raw s x) (raw t y) := ⟨f,(Figure.Gate.Zero.below d f r.1).mp u⟩
  obtain ⟨_,_,z,p,k⟩ := Figure.Gate.Zero.add_rank d f r u
  rw [← k,match_iff (z ▸ Beyond.inner_add i j m),← z]
  exact .sum i j m ((match_iff i).mp a) ((match_iff j).mp b)


theorem full (h : ∀ v, v < o → 0 < v → IsPrincipal (· + ·) v →
    (∀ d, d < v → Covered K d) → Covered K v) : Full K o := by
  intro v l
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases (show 0 ≤ v from zero_le).eq_or_lt with e|e
    · rw [← e];exact zero _
    by_cases c : IsPrincipal (· + ·) v
    · exact h v l e c (fun d f => ih d f (f.trans l))
    obtain ⟨a,b,d,p,u,w,j,r⟩ := Powers.split e c
    rw [← r];exact sum_left (ih a u (u.trans l)) d p (ih b w (w.trans l)) j


theorem product (m : Base a) (r : Covered K a) (b : Covered K o) (l : o < epsilonAbove a) :
    Covered K (a * ω ^ o) := by
  rcases (show 0 ≤ o from zero_le).eq_or_lt with e|e
  · rw [← e,opow_zero,mul_one];exact r
  obtain ⟨s,x,rfl,f⟩ := Short.exists K m.pos (r.1.trans (Higher.aboveJ K))
  have i := (Beyond.inner f).mpr r.1
  have d := (deep i).mpr m
  have z := cert i d
  obtain ⟨_,_,c⟩ := door z
  obtain ⟨t,y,rfl,h⟩ := Short.exists K e (b.1.trans (Higher.aboveJ K))
  have j := (Beyond.inner h).mpr b.1
  have k : (raw t y).2 < (four (raw s x)).2 := by
    rw [c.eq];exact (Figure.Nest.rank_lt _ _).mp (l.trans_eq c.rank.symm)
  obtain ⟨_,_,g,_,u,_⟩ := c.local_rank h.1 (l.trans_eq c.rank.symm)
  rw [← u,match_iff (g ▸ z.join j k),← g]
  exact .join i j ⟨d,(Eps.bound i j d).mpr k⟩ ((match_iff i).mp r) ((match_iff j).mp b)

theorem successor (m : Base a) (r : Covered K a) (l : epsilonAbove a < J K) : Covered K (epsilonAbove a) := by
  obtain ⟨s,x,rfl,f⟩ := Short.exists K m.pos (r.1.trans (Higher.aboveJ K))
  have i := (Beyond.inner f).mpr r.1
  have d := (deep i).mpr m
  have z := cert i d
  obtain ⟨_,_,c⟩ := door z
  have b := Beyond.inner_of (c.eq ▸ z.top) (c.rank.trans_lt l)
  rw [← c.rank,match_iff b,← c.eq]
  exact .rise i d (show Inner K (four (raw s x)) from c.eq.symm ▸ b).2 ((match_iff i).mp r)

theorem principal (p : IsPrincipal (· + ·) o) (m : Base a) (l : a < o) (u : o < epsilonAbove a)
    (ih : ∀ d, d < o → Covered K d) : Covered K o := by
  let r := log ω o - log ω a
  have e : a * ω ^ r = o := by
    have z := Ordinal.add_sub_cancel_of_le (log_mono_right ω l.le)
    calc
      _ = ω ^ log ω a * ω ^ r := by rw [Power.logarithm m.pos m.principal]
      _ = o := by rw [← opow_add,show log ω a + r = _ from z,Power.logarithm (m.pos.trans l) p]
  have w := Power.logarithm (m.pos.trans l) p
  have v : r < o := (Ordinal.sub_le_self _ _).trans_lt ((log_le_self _ _).lt_of_ne (fun f =>
    u.not_ge (epsilonAbove_le l (by rw [f] at w;exact w))))
  exact e ▸ product m (ih _ l) (ih _ v) (v.trans u)

theorem full_iff (h : o ≤ J K) : Full K o ↔ ∀ v, v < o → Limit v → Covered K v := by
  refine ⟨fun f v l _ => f _ l,fun f => full ?_⟩
  intro v l z c ih
  by_cases b : Base v
  · rcases (Order.one_le_iff_ne_zero.mpr z.ne').eq_or_lt with w|w
    · rw [← w];exact one K
    by_cases g : Limit v
    · exact f v l g
    obtain ⟨a,m,u,r⟩ := predecessor w (b.resolve_left w.ne') g
    rw [← r];exact successor m (ih a u) (r.trans_lt (l.trans_le h))
  obtain ⟨a,m,u,r⟩ := bracket z b
  exact principal c m u r ih

end R5Global.Layers.Eps.Global
