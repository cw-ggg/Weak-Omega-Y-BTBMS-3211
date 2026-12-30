import R5HigherFull

/-! 每一个已解的主指数都产生无穷多个无条件双向覆盖的区间。 -/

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

def Solved (K : ℕ) (o : Ordinal.{0}) := ∃ s x, Form K (raw s x) ∧ R x = o

variable {o u : Ordinal.{0}}

theorem bump (d : Solved K o) : Solved K (o+1) := by
  obtain ⟨s,x,a,rfl⟩ := d
  have f := a.bump
  obtain ⟨v,z,e,_⟩ := Figure.Gate.Zero.real f.short
  rw [e] at f
  exact ⟨_,_,f,by rw [Figure.Gate.Zero.bump_rank e,Order.succ_eq_add_one]⟩

theorem bumps (d : Solved K o) (n : ℕ) : Solved K (o+n) := by
  induction n with
  | zero => simpa using d
  | succ n ih => rw [Nat.cast_succ,← add_assoc];exact bump ih

theorem plus (d : Form K (raw s x)) (c : Figure.Gate.Zero.Clean s.val.val)
    (a : Solved K o) (l : o < R x * ω) : Solved K (R x + o) := by
  obtain ⟨t,y,b,rfl⟩ := a
  obtain ⟨v,z,e,h,k⟩ := Figure.Gate.Zero.add_rank d.short c b.short l
  have m := d.plus b ⟨c,(Figure.Gate.Zero.below d.short c b.short.1).mp l⟩
  rw [e] at m;exact ⟨_,_,m,k⟩

theorem multiples (d : Form K (raw s x)) (c : Figure.Gate.Zero.Clean s.val.val) (n : ℕ) :
    Solved K (R x * (n+1 : ℕ)) := by
  induction n with
  | zero => rw [Nat.cast_one,mul_one];exact ⟨_,_,d,rfl⟩
  | succ n ih =>
    have l := (isNormal_mul_right d.short.1.info.1).strictMono (natCast_lt_omega0 (n+1))
    rw [Nat.add_comm (n+1) 1,Nat.cast_add,Nat.cast_one,mul_add,mul_one];exact plus d c ih l

variable (g : Translation)

theorem interval (d : Form K (raw s x)) (c : Figure.Gate.Zero.Clean s.val.val) (n : ℕ)
    (l : R x * n ≤ o) (b : o < R x * n + ω) : Covered g K o := by
  have h := Ordinal.add_sub_cancel_of_le l
  obtain ⟨m,z⟩ := Ordinal.lt_omega0.mp ((isNormal_add_right _).strictMono.lt_iff_lt.mp (h.trans_lt b))
  rw [← h,z]
  cases n with
  | zero => rw [Nat.cast_zero,mul_zero,zero_add];exact finite _ _ _
  | succ n =>
    obtain ⟨t,y,a,e⟩ := bumps (multiples d c n) m
    rw [← e];exact (match_iff g a.short).mpr (.form a)

theorem five_interval (K n : ℕ) (l : Five K * n ≤ o) (b : o < Five K * n + ω) :
    Covered g K o := by
  have c := Figure.Gate.Zero.fixed_clean (five_form K).short (by
    rw [← Figure.Nest.Power.raw_cap];exact Figure.Nest.Power.cap_matched _)
  exact interval g (five_form K) c n l b

theorem result (a : Window (K+1) s.val.val) (e : rho s = R x) (h : Covered g K (index s)) :
    Success (run g) (raw s x) := pair g (power g (covered g a e h))

theorem towers (a : Roof K j 0 p) (n : ℕ) :
    Success (run g) (send K (Figure.Gate.Zero.tower K j p n)) :=
  added (Figure.Gate.Zero.tower_form a n).1 g

end R5Global.Layers.Higher
