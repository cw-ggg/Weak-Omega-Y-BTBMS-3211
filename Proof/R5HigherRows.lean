import R5HigherBack

/-! 每个零父号开区间都从余类中消失。所有同根行合起来覆盖至末 5。 -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global.Layers.Higher
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index Roof pack Occupied)
open R5Series.Figure.Gate.Zero (Side Form CoreY CoreB)
open R5Series.Figure.Gate.Zero.Side (weak ordinary)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window low Can)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY stop)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank chambers)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K j r n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
open R5Series.Figure.Nest.Power (row raw_row)
open R5Series.Figure.Gate.Zero (row_roof)

theorem zero_free (a : Roof K j 0 p) (b : Short K q) (l : (Figure.cut p j).2 < q.2)
    (u : q.2 < p.2) : ¬ CoreY K q.1 := by
  intro h
  obtain ⟨v,m,d,rfl⟩ := (Figure.Gate.Zero.occupied_iff a b.1 l u).mpr h.1
  exact blocked a (Figure.Gate.Zero.small a m d) d h

theorem floor (K n : ℕ) : (Figure.cut (row K (n+1)) (2+(n+1))).2 = (row K n).2 := by
  have w := row_roof K n
  rw [raw_row] at w
  obtain ⟨_,h,_⟩ := Figure.Gate.Zero.ground w
  rw [raw_row,raw_row,h,orow,orow,R5PointAnchor.double_zero (Ord.M_succ _ _) (Ord.M_ready _ _)];rfl

noncomputable abbrev Five (K : ℕ) := R (Ord.Mk (K+1))

theorem low_free (a : Short K p) (l : (row K 0).2 ≤ p.2) (u : p.2 < (row K n).2) : Free K p := by
  induction n with
  | zero => exact (l.not_gt u).elim
  | succ n ih =>
    rcases lt_trichotomy p.2 (row K n).2 with b|b|b
    · exact ih b
    · have g := Figure.Gate.row_good K n
      obtain rfl : p = row K n := Prod.ext ((a.1.equal (Figure.Gate.short_good g).1).mpr b) b
      exact .inr (.good g)
    exact .inl (zero_free (row_roof K n) a (by rw [floor];exact b) u)

theorem to_five (a : Short K (raw s x)) (l : J K ≤ R x) (u : R x < Five K) : Free K (raw s x) := by
  obtain ⟨n,d⟩ := R5PointAnchor.cofinal u
  rcases d.eq_or_lt with d|d
  · have h : x = orow (K+1) n := Figure.Gate.Anchor.eq_rank d
    subst x
    have g := Figure.Gate.row_good K n
    rw [raw_row] at g
    have e := (a.1.equal (Figure.Gate.short_good g).1).mpr rfl
    obtain rfl : s = wrow (K+1) n := Subtype.ext (Subtype.ext e)
    exact .inr (.good g)
  exact low_free (n:=n) a (by rw [raw_row,orow,Ord.M_zero];exact
    (le_of_not_gt fun b => l.not_gt (by rw [J,jump_eq];exact (Figure.Nest.rank_lt _ _).mpr b)))
    (by rw [raw_row];exact (Figure.Nest.rank_lt _ _).mp d)

theorem bound (K : ℕ) : J K * ω < Five K ∧ Five K < M K := by
  have b : J K < Five K := by
    rw [J,Five,← m_value,R5Global.less,R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+2),five_val]
    exact .cons (.cons (.cons (.cons (.cons .nil))))
  have m : Five K < M K := by
    rw [Five,M,← m_value,← eight_eq,R5Global.less,five_val,eight,high_val]
    exact .cons (.cons (.cons (.cons (.cons (.rel (by decide : 5 < 8))))))
  have v : ω ^ Five K = Five K := m_fixed K
  have c : IsPrincipal (· + ·) (Five K) := by rw [← v];exact isPrincipal_add_omega0_opow _
  have g : 1 < Five K := by simpa [Order.succ_eq_add_one] using (Order.succ_le_iff.mpr (Jump.pos K)).trans_lt b
  have y : ω ^ J K = J K := by
    rw [J,entry_rank (by omega : 1 ≤ K+2),OneY.PairPTO.epsilonAbove_fixed]
  have a := (isNormal_opow one_lt_omega0).strictMono (c b g)
  change ω ^ (J K + 1) < ω ^ Five K at a
  rw [← Order.succ_eq_add_one,opow_succ,y,v] at a;exact ⟨a,m⟩

theorem cleared (a : Window (K+1) s.val.val) (e : rho s = R x) (l : J K ≤ index s) (u : index s < Five K) :
    Removed s.val.val := by
  obtain ⟨d,w⟩ := reduce a e ((Jump.pos K).trans_le l) (u.trans (bound K).2)
  refine ⟨_,_,d,congrArg Prod.fst w,?_⟩
  obtain ⟨v,z,h,b⟩ := Figure.Gate.Zero.real d
  obtain ⟨y,k,_,f⟩ := Level.paired a e
  obtain rfl : y = z := Subtype.ext (Subtype.ext (f.symm.trans (congrArg Prod.snd h)))
  rw [h];exact to_five b (l.trans_eq k.symm) (k.trans_lt u)

end R5Global.Layers.Higher
