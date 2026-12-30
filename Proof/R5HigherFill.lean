import R5HigherStrict

/-! 初段覆盖等价。要求剩余外部接口的地方只在 J 以下。 -/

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

def Lower (K : ℕ) (o : Ordinal.{0}) (p : Data) := ∃ v z, p = raw v z ∧ Short K (raw v z) ∧ R z < o

theorem Lower.short {o} (a : Lower K o p) : Short K p := by obtain ⟨_,_,rfl,b,_⟩ := a;exact b

theorem Lower.weak {o t} (m : o ≤ t) (a : Lower K o p) : Lower K t p := by
  obtain ⟨_,_,rfl,b,d⟩ := a;exact ⟨_,_,rfl,b,d.trans_le m⟩

theorem lower_add {o} (a : Short K p) (b : Short K q) (l : Figure.Gate.Zero.Fits p q)
    (t : Lower K o (Figure.Gate.Zero.add p q)) : Lower K o p ∧ Lower K o q := by
  obtain ⟨s,x,rfl,r⟩ := Figure.Gate.Zero.real a
  obtain ⟨v,y,rfl,u⟩ := Figure.Gate.Zero.real b
  obtain ⟨w,z,d,c,h⟩ := Figure.Gate.Zero.add_rank r l.1 u ((Figure.Gate.Zero.below r l.1 u.1).mpr l.2)
  rw [d] at t
  obtain ⟨_,_,e,_,f⟩ := t
  obtain ⟨rfl,rfl⟩ := Figure.Nest.raw_inj e
  rw [h] at f
  exact ⟨⟨_,_,rfl,r,lt_of_le_of_lt (self_le_add_right _ _) f⟩,
    ⟨_,_,rfl,u,lt_of_le_of_lt (self_le_add_left _ _) f⟩⟩

theorem row_below (K n : ℕ) : (row K n).2 < (Ord.Mk (K+1)).val.val := by
  rw [raw_row]
  exact (Figure.Nest.rank_lt _ _).mp (R5PointAnchor.smaller (by
    intro h;rw [Ord.codeM] at h;contradiction) n)

theorem clean_row (b : Short K p) (d : Figure.Gate.Zero.Clean p.1) (l : (row K 0).2 ≤ p.2)
    (m : p.2 ≤ (row K n).2) : Form K p ∨ ∃ j q r, Roof K j 0 q ∧ q.2 < (Ord.Mk (K+1)).val.val ∧
      Short K r ∧ r.2 < q.2 ∧ p = pack j 0 q r := by
  have f {i} (h : p.2 = (row K i).2) : Form K p := by
    have g := Figure.Gate.row_good K i
    obtain rfl : p = row K i := Prod.ext ((b.1.equal (Figure.Gate.short_good g).1).mpr h) h
    exact .good g
  induction n with
  | zero => exact .inl (f (m.antisymm l))
  | succ n ih =>
    rcases m.eq_or_lt with c|c
    · exact .inl (f c)
    rcases le_or_gt p.2 (row K n).2 with h|h
    · exact ih h
    have w := row_roof K n
    obtain ⟨t,e,k,r⟩ := (Figure.Gate.Zero.occupied_iff w b.1 (by rw [floor];exact h) c).mpr d
    exact .inr ⟨_,_,_,w,row_below K _,Figure.Gate.Zero.small w e k,k,r⟩

variable (g : Translation)

def All (K : ℕ) (o : Ordinal.{0}) := ∀ p, Lower K o p → Range g (send K p)

theorem fill (h : All g K (J K)) : All g K (Five K * ω) := by
  intro p a
  induction p using (measure width).wf.induction with
  | h p ih =>
    have b := a.short
    by_cases c : Figure.Gate.Zero.Clean p.1
    · obtain ⟨s,x,rfl,t,l⟩ := a
      rcases lt_or_ge (R x) (J K) with u|u
      · exact h _ ⟨_,_,rfl,t,u⟩
      rcases lt_trichotomy (R x) (Five K) with z|z|z
      · obtain ⟨n,m⟩ := R5PointAnchor.cofinal z
        have y : (row K 0).2 ≤ (raw s x).2 := by
          rw [raw_row,orow,Ord.M_zero]
          exact le_of_not_gt fun e => u.not_gt (by rw [J,jump_eq];exact (Figure.Nest.rank_lt _ _).mpr e)
        have upper : (raw s x).2 ≤ (row K n).2 := by
          rw [raw_row];exact le_of_not_gt fun e => m.not_gt ((Figure.Nest.rank_lt _ _).mpr e)
        rcases clean_row t c y upper with d|⟨j,q,r,w,k,f,e,eq⟩
        · exact .form d
        rw [eq];apply Range.plug w f e
        apply ih
        · change width r < width (raw s x)
          rw [eq,(Figure.Gate.Zero.sync f.1 w e).2];have := w.wide;omega
        obtain ⟨v,y,rfl,m⟩ := Figure.Gate.Zero.real f
        have u : R y < Five K := (Figure.Nest.rank_lt _ _).mpr (e.trans k)
        have a : Five K < Five K * ω := by
          simpa using (isNormal_mul_right (five_form K).short.1.info.1).strictMono one_lt_omega0
        exact ⟨_,_,rfl,m,u.trans a⟩
      · obtain rfl : x = Ord.Mk (K+1) := Figure.Gate.Anchor.eq_rank z
        have d := (t.1.equal (five_form K).short.1).mpr rfl
        obtain rfl : s = five (K+1) := Subtype.ext (Subtype.ext d)
        exact .form (five_form K)
      exact (l.not_ge (Ordinary.principal_le z (Figure.Gate.Zero.principal b c))).elim
    obtain ⟨r,t,u,v,f,rfl⟩ := (Figure.Gate.Zero.factor b).mp c
    obtain ⟨x,y⟩ := lower_add u v f a
    obtain ⟨_,_,_,_,i,j⟩ := Figure.Gate.Zero.sizes u v
    exact .plus u v f (ih _ i x) (ih _ j y)

end R5Global.Layers.Higher
