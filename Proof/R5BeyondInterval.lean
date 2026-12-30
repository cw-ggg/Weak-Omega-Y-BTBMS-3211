import R5BeyondPoints
/-! 整段 ω^ω 和两个更高的开区间包含在可执行覆盖中。 -/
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
open Higher (M)
variable {o v : Ordinal.{0}}

theorem from_local (a : Local K (raw s x)) (l : s.val.val < limit K) (g : Translation)
    (m : Range g (send K (raw s x))) : Covered g (K+1) (R x) := by
  obtain ⟨u,y,e,b,d,r⟩ := local_lt a l
  obtain ⟨rfl,rfl⟩ := Figure.Nest.raw_inj e
  obtain ⟨t,w,f,k⟩ := attach b (d.trans_lt r)
  refine ⟨r.trans (bound K),?_⟩
  intro v z h p i
  obtain rfl := Level.unique w h ((f.trans d).trans i.symm)
  have t : raw t z = send K (raw _ x) := Prod.ext k
    (((show EqualRank t.val.val z.val.val from ⟨_,_,rfl,rfl,p⟩).identify (transfer a l).1).mp k)
  rw [t];exact m

theorem edge_points (K : ℕ) : Range source (send K (eightAt K)) ∧ Range source (send K (nineAt K)) := by
  have h (p : Data) (a : edges.toOrdinary p.1 = some p.2) : Range source p :=
    base _ ((Translation.merge_iff _ _ _ _).mpr (.inr ((Translation.merge_iff _ _ _ _).mpr (.inl a))))
  constructor
  · apply h;apply (Translation.merge_iff _ _ _ _).mpr;left
    exact (fwd _).mpr ⟨K,eightAt K,rfl,.cons (.cons (.rel (by decide : 2 < 3))),if_pos rfl⟩
  apply h;apply (Translation.merge_iff _ _ _ _).mpr;right
  exact (fwd _).mpr ⟨K,nineAt K,rfl,.cons (.cons (.rel (by decide : 2 < 3))),if_pos rfl⟩

theorem solved_eight (K : ℕ) : Covered source (K+1) (M K) := by
  have a := (edge_points K).1
  have b := eight_here K
  have l : (eightAt K).1 < limit K := .cons (.cons (.rel (by decide : 2 < 3)))
  rw [eight_raw] at a b l
  exact from_local b l _ a
theorem solved_nine (K : ℕ) : Covered source (K+1) (N K) := by
  have a := (edge_points K).2
  have b := nine_here K
  have l : (nineAt K).1 < limit K := .cons (.cons (.rel (by decide : 2 < 3)))
  rw [nine_raw] at a b l
  exact from_local b l _ a

theorem initial_eight (K : ℕ) : Full source (K+1) (M K * scale) ↔ Full source (K+1) (M K) :=
  interval_iff _ (solved_eight K)

theorem initial_nine (K : ℕ) : Full source (K+1) (N K * scale) ↔ Full source (K+1) (N K) :=
  interval_iff _ (solved_nine K)

variable (g : Translation)

theorem multiple (a : Covered g K o) (l : 0 < o) (c : IsPrincipal (· + ·) o)
    (b : Covered g K v) (u : v < o * ω) (n : ℕ) : Covered g K (o * n + v) ∧ o * n + v < o * ω := by
  induction n with
  | zero => rw [Nat.cast_zero,mul_zero,zero_add];exact ⟨b,u⟩
  | succ n ih =>
    have z : o < o * ω := by simpa using (isNormal_mul_right l).strictMono one_lt_omega0
    rw [Nat.add_comm n 1,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_assoc]
    exact ⟨sum_left g a l c ih.1 ih.2,cap_principal _ l z ih.2⟩

theorem powers_of (a : Covered g K o) (l : 0 < o) (c : IsPrincipal (· + ·) o) (m : ℕ) :
    Covered g K (o * ω ^ (m : Ordinal.{0})) ∧ 0 < o * ω ^ (m : Ordinal.{0}) ∧
      IsPrincipal (· + ·) (o * ω ^ (m : Ordinal.{0})) := by
  induction m with
  | zero => simpa using And.intro a (And.intro l c)
  | succ m ih =>
    rw [Nat.cast_succ,← Order.succ_eq_add_one,opow_succ,← mul_assoc]
    exact ⟨product g ih.1 ih.2.1 ih.2.2,mul_pos ih.2.1 omega0_pos,cap_principal _ ih.2.1⟩

theorem interval (a : Covered g K o) (l : scale ≤ o) (c : IsPrincipal (· + ·) o) (m n : ℕ)
    (d : o * ω ^ (m : Ordinal.{0}) * n ≤ v)
    (e : v < o * ω ^ (m : Ordinal.{0}) * n + scale) : Covered g K v := by
  have t : 0 < scale := opow_pos _ omega0_pos
  obtain ⟨b,k,f⟩ := powers_of g a (t.trans_le l) c m
  have r := Ordinal.add_sub_cancel_of_le d
  have u := (isNormal_add_right _).strictMono.lt_iff_lt.mp (r.trans_lt e)
  have z := u.trans_le (l.trans ((Ordinal.le_mul_left _ (opow_pos (m : Ordinal.{0}) omega0_pos)).trans
    (Ordinal.le_mul_left _ omega0_pos)))
  rw [← r];exact (multiple g b k f (initial g K _ u) z n).1

theorem high_interval (K m n : ℕ) (a : o = M K ∨ o = N K)
    (d : o * ω ^ (m : Ordinal.{0}) * n ≤ v)
    (e : v < o * ω ^ (m : Ordinal.{0}) * n + scale) : Covered source (K+1) v := by
  have l := (minimum (limit_core K)).trans (Higher.aboveJ K).le
  rcases a with rfl|rfl
  · exact interval _ (solved_eight K) l (by rw [M,← Ord.Vfixed (K+1) 1];exact isPrincipal_add_omega0_opow _) m n d e
  exact interval _ (solved_nine K) (l.trans (gap_nine K).1.le)
    (by rw [← fixed_nine K];exact isPrincipal_add_omega0_opow _) m n d e

end R5Global.Layers.Beyond
