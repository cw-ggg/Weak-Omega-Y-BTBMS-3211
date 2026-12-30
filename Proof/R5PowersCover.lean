import R5PowersRun
/-! 由实际成功图定义的窗口覆盖。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Global.Layers.Powers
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
open Beyond (N)
variable {a : Ordinal.{0}} {i : Key}

def Covered (K : ℕ) (o : Ordinal.{0}) := o < J K ∧ ∀ (s : GeneratedExpr) (x : Cut),
    Window K s.val.val → rho s = R x → index s = o → Range source (raw s x)

def Full (K : ℕ) (o : Ordinal.{0}) := ∀ v, v < o → Covered K v

theorem result (w : Window K s.val.val) (e : rho s = R x) (h : Covered K (index s)) :
    Higher.Success sums (raw s x) := pair _ (h.2 _ _ w e rfl)

theorem old (a : Beyond.Covered Beyond.source K o) : Covered K o :=
  ⟨a.1,fun s x b e k => .base ((Beyond.power_graph _).mpr (a.2 s x b e k))⟩

theorem zero (K : ℕ) : Covered K 0 := old (Beyond.zero _ _)
theorem one (K : ℕ) : Covered K 1 := old (Beyond.one _ _)
theorem match_iff (a : Inner K (raw s x)) : Covered K (R x) ↔ Range source (Beyond.up K (raw s x)) := by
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


def AtKey (i : Key) (K : ℕ) (a : Ordinal.{0}) := ∃ x : Cut, (key i K).2 = x.val.val ∧ R x = a

theorem at_one (K : ℕ) : AtKey .one K 1 := Figure.Gate.unit_value _

theorem at_eight (K : ℕ) : AtKey .eight (K+1) (M K) := by
  refine ⟨_,?_,rfl⟩;change (Beyond.eightAt K).2 = _;rw [Beyond.eight_raw];rfl

theorem at_nine (K : ℕ) : AtKey .nine (K+1) (N K) := by
  refine ⟨_,?_,rfl⟩;change (Beyond.nineAt K).2 = _;rw [Beyond.nine_raw];rfl

theorem at_high (a : o = M K ∨ o = N K) : ∃ i, AtKey i (K+1) o := by
  rcases a with rfl|rfl
  · exact ⟨_,at_eight K⟩
  exact ⟨_,at_nine K⟩

theorem AtKey.step (m : AtKey i K a) (r : Covered K o) (p : 0 < o) (l : o < epsilonAbove a) :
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
  exact .power i j k ((match_iff j).mp r)

theorem AtKey.bounds (m : AtKey i K a) : 0 < a ∧ IsPrincipal (· + ·) a ∧ epsilonAbove a ≤ J K := by
  obtain ⟨z,d,rfl⟩ := m
  obtain ⟨s,x,t,y,b,h,c⟩ := cert i K
  have e : x = z := Subtype.ext (Subtype.ext ((congrArg Prod.snd b.symm).trans d))
  subst z;rw [b] at h
  exact ⟨c.start.info.1,((Ordinary.clean_iff _).mp c.outer).2,
    epsilonAbove_le ((Beyond.inner h.1).mp h) (fixedJ _)⟩

theorem AtKey.cover (m : AtKey i K a) : Covered K a := by
  cases i with
  | one =>
    obtain ⟨x,e,rfl⟩ := m
    obtain ⟨y,d,h⟩ := Figure.Gate.unit_value K
    obtain rfl : x = y := Subtype.ext (Subtype.ext (e.symm.trans d))
    rw [h];exact one K
  | eight =>
    cases K with
    | zero =>
      obtain ⟨x,e,rfl⟩ := m
      obtain ⟨y,d,h⟩ := Figure.Gate.unit_value 0
      obtain rfl : x = y := Subtype.ext (Subtype.ext (e.symm.trans d))
      rw [h];exact one 0
    | succ K =>
      obtain ⟨x,e,rfl⟩ := m
      obtain ⟨y,d,h⟩ := at_eight K
      obtain rfl : x = y := Subtype.ext (Subtype.ext (e.symm.trans d))
      rw [h];exact old (Beyond.solved_eight K)
  | nine =>
    cases K with
    | zero =>
      obtain ⟨x,e,rfl⟩ := m
      obtain ⟨y,d,h⟩ := Figure.Gate.unit_value 0
      obtain rfl : x = y := Subtype.ext (Subtype.ext (e.symm.trans d))
      rw [h];exact one 0
    | succ K =>
      obtain ⟨x,e,rfl⟩ := m
      obtain ⟨y,d,h⟩ := at_nine K
      obtain rfl : x = y := Subtype.ext (Subtype.ext (e.symm.trans d))
      rw [h];exact old (Beyond.solved_nine K)

theorem AtKey.product (m : AtKey i K a) (r : Covered K o) (l : o < epsilonAbove a) :
    Covered K (a * ω ^ o) := by
  rcases (show 0 ≤ o from zero_le).eq_or_lt with e|e
  · rw [← e,opow_zero,mul_one];exact m.cover
  exact m.step r e l

end R5Global.Layers.Powers
