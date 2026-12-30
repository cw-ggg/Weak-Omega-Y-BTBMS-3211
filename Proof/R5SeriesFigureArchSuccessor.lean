import R5SeriesFigureArchEpsilon

/-! 若一个指标的下标增量为 ω 的相应次幂，则其后继也满足这一公式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Series.Figure.Gate.Arch
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global.Level (Slice)
open Grid (Trace Roll Stamp dbl)
open Layer (Points After)
open Nest (Level Bridge Matched)
open Fall (Step Mark four)
open OneY.Normalization (push)
variable {K j r i n a d e h : ℕ} {v y u w : GeneratedExpr} {z x t b : Cut}
  {A B C D : Table} {p q s : Data}
noncomputable section
open Ordinal
open scoped Ordinal
variable {α : Ordinal.{0}} {u' w' y' : GeneratedExpr} {x' b' t' : Cut}

def Price (K : ℕ) (b : Cut) := ∀ {v z y x u w t}, Link K v z y x u b w t →
  ∀ {α : Ordinal.{0}}, R z = eps α → R t = eps (α + ω ^ R b)

theorem Source.price (g : Source K u b a i v z y x) (f : Price K b) (h : R z = eps α) (n : ℕ) :
    R (child x n) = eps (α + ω ^ R b * n) := by
  induction n with
  | zero => rw [← (Nest.raw_inj g.initial).2,Nat.cast_zero,mul_zero,add_zero,h]
  | succ n ih =>
    obtain ⟨_,_,k⟩ := g.step n
    rw [f k ih,Nat.cast_succ,mul_add,mul_one,add_assoc]

theorem Source.rank (g : Source K u b a i v z y x) (f : Price K b) (h : R z = eps α) :
    R x = eps (α + ω ^ Order.succ (R b)) := by
  rw [R5PointAnchor.rank_limit g.active,opow_succ,← sum_nat _ _ (opow_pos _ omega0_pos)]
  exact congrArg iSup (funext (g.price f h))

theorem step_price (k : Link K v z y x u' b' w' t') (e : R b' = Order.succ (R b))
    (f : Price K b) (h : R z = eps α) : R t' = eps (α + ω ^ R b') := by
  rcases (show 0 ≤ R b from zero_le).eq_or_lt with l|l
  · have h0 : R b' = 1 := by rw [e,← l,Order.succ_eq_add_one,zero_add]
    have r : raw u' b' = unit K := by
      obtain ⟨b0,s0,k0⟩ := unit_value K
      have h1 : (raw u' b').2 = (unit K).2 := by rw [s0,Anchor.eq_rank (h0.trans k0.symm)];rfl
      exact Prod.ext ((k.cap.1.equal (short_unit _).1).mpr h1) h1
    have g : Holds K (raw v z) (unit K) := ⟨_,_,_,_,_,_,_,_,rfl,r.symm,k⟩
    rw [h0,opow_one];exact unit_price g h (by rw [← r,k.eq])
  have h0 : R b < R b' := (Order.lt_succ _).trans_eq e.symm
  obtain ⟨u0,d0,_⟩ := represent l (h0.trans ((Nest.rank_lt _ _).mpr k.cap.2))
  obtain ⟨w,t,j0⟩ := k.down d0 h0.le
  obtain ⟨u1,b1,p0,m⟩ := Zero.real d0.bump
  have t0 := Anchor.eq_rank ((Zero.bump_rank p0).trans e.symm)
  have c : raw u1 b1 = raw u' b' := Prod.ext ((m.1.equal k.cap.1).mpr (by rw [t0];rfl)) (by rw [t0];rfl)
  have g := link_loop j0 k (p0.trans c)
  have r0 := g.rank f (f j0 h)
  have a0 : ω ^ R b < ω ^ Order.succ (R b) := (isNormal_opow one_lt_omega0).strictMono (Order.lt_succ _)
  rw [add_assoc,add_omega0_opow a0,← e] at r0;exact r0

end
end R5Series.Figure.Gate.Arch
