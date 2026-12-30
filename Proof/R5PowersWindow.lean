import R5PowersFrontier
/-! 整套递归的局部覆盖与可判余类。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Global.Layers.Powers.Global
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
variable {a o v : Ordinal.{0}} {i : Key}

def Covered (K : ℕ) (o : Ordinal.{0}) := o < J K ∧ ∀ (s : GeneratedExpr) (x : Cut),
    Window K s.val.val → rho s = R x → index s = o → Range Beyond.source (raw s x)

def Full (K : ℕ) (o : Ordinal.{0}) := ∀ v, v < o → Covered K v

theorem local_cover (h : Powers.Covered K o) : Covered K o :=
  ⟨h.1,fun _ _ w e z => local_range (h.2 _ _ w e z) w.1⟩

theorem initial (K : ℕ) : Full K E := fun _ l => local_cover (Powers.initial K _ l)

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


theorem step_key (m : AtKey i K a) (r : Covered K o) (p : 0 < o) (l : o < epsilonAbove a) :
    Covered K (a * ω ^ o) := by
  obtain ⟨z,d,rfl⟩ := m
  obtain ⟨s,x,t,y,b,h,c⟩ := cert i K
  have e : x = z := Subtype.ext (Subtype.ext ((congrArg Prod.snd b.symm).trans d))
  subst z
  obtain ⟨u,v,rfl,f⟩ := Short.exists K p (r.1.trans (Higher.aboveJ K))
  have j := (Beyond.inner f).mpr r.1
  have k : (raw u v).2 < (four (key i K)).2 := by
    rw [b,c.eq];exact (Figure.Nest.rank_lt _ _).mp (l.trans_eq c.rank.symm)
  obtain ⟨w,q,g,_,z,_⟩ := c.local_rank f.1 (l.trans_eq c.rank.symm)
  rw [← b] at g
  have d := (cert i K).join j k
  rw [← z,match_iff (g ▸ d),← g]
  exact .project i j k ((match_iff j).mp r)

theorem full (h : ∀ v, v < o → 0 < v → IsPrincipal (· + ·) v →
    (∀ d, d < v → Covered K d) → Covered K v) : Full K o := by
  intro v l
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases (show 0 ≤ v from zero_le).eq_or_lt with e|e
    · rw [← e];exact local_cover (Powers.zero _)
    by_cases c : IsPrincipal (· + ·) v
    · exact h v l e c (fun d f => ih d f (f.trans l))
    obtain ⟨a,b,d,p,u,w,j,r⟩ := split e c
    rw [← r];exact sum_left (ih a u (u.trans l)) d p (ih b w (w.trans l)) j


theorem product (m : AtKey i K a) (r : Covered K o) (l : o < epsilonAbove a) :
    Covered K (a * ω ^ o) := by
  rcases (show 0 ≤ o from zero_le).eq_or_lt with e|e
  · rw [← e,opow_zero,mul_one];exact local_cover m.cover
  exact step_key m r e l

theorem next_eps (m : AtKey i K a) : Full K (epsilonAbove a) ↔ Full K a := by
  refine ⟨fun h d l => h _ (l.trans (epsilonAbove_lt _)),fun h => full ?_⟩
  intro o u _ p ih
  rcases lt_trichotomy o a with l|l|l
  · exact h _ l
  · rw [l];exact local_cover m.cover
  obtain ⟨d,v,rfl⟩ := factor m l.le p
  have w := Power.logarithm (m.bounds.1.trans l) p
  have z := v.trans_lt ((log_le_self _ _).lt_of_ne (fun e => u.not_ge (epsilonAbove_le l (by rw [e] at w;exact w))))
  exact product m (ih _ z) (z.trans u)

end R5Global.Layers.Powers.Global
