import R5LayersBack

/-! 真实的整段覆盖。任意有限倍的低层 J 之后可跟任意已解的小尾。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Global.Layers
open R5Series
open R5Series.Figure (Data raw tierB)
open R5Global.Level (Slice place unplace)
open R5Global.Power (tag Window low)
open R5Global.Exponents
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K : ℕ} {s t : GeneratedExpr} {x : Cut} {p : Data}

open Jump (front rawJ)
open Level (J)
variable (g : Translation)

open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table

def Covered (K : ℕ) (o : Ordinal.{0}) := ∃ s : GeneratedExpr, ∃ f : Forest,
    Window (K+1) s.val.val ∧ index s = o ∧ Range g (s.val.val,f)

theorem covered (a : Window (K+1) s.val.val) (e : rho s = R x) (h : Covered g K (index s)) :
    (run g).toOrdinary s.val.val = some x.val.val ∧ (run g).toWeak x.val.val = some s.val.val ∧
    EqualRank s.val.val x.val.val := by
  obtain ⟨t,f,w,z,r⟩ := h
  obtain rfl := Level.unique a w z.symm
  have d : f = x.val.val := ((rank g r).identify (show EqualRank s.val.val x.val.val from
    ⟨_,_,rfl,rfl,e⟩)).mp rfl
  subst f;exact pair _ (power _ r)

theorem covered_add {o : Ordinal.{0}} (a : Covered g K o) (l : o < J K * ω) :
    Covered g K (J K + o) := by
  obtain ⟨t,f,w,rfl,h⟩ := a
  obtain ⟨v,u,e,d⟩ := Jump.weak w l
  exact ⟨v,_,u,e,by rw [d];exact Range.jump h ⟨w,(Jump.lt w).mpr l⟩⟩

theorem multiple {o : Ordinal.{0}} (a : Covered g K o) (l : o < J K * ω) (n : ℕ) :
    Covered g K (J K * n + o) ∧ J K * n + o < J K * ω := by
  induction n with
  | zero => rw [Nat.cast_zero,mul_zero,zero_add];exact ⟨a,l⟩
  | succ n ih =>
    have b : J K < J K * ω := by simpa using (isNormal_mul_right (Jump.pos K)).strictMono one_lt_omega0
    rw [Nat.add_comm n 1,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_assoc]
    exact ⟨covered_add g ih.1 ih.2,cap_principal _ (Jump.pos K) b ih.2⟩

theorem finite (K n : ℕ) : Covered g K n := by
  induction n with
  | zero =>
    let t := OmegaY.PTO.root (K+1+2)
    exact ⟨t,_,stamp_window _,by rw [Nat.cast_zero];exact wt_empty (base_size _).le,seed g (K+1)⟩
  | succ n ih =>
    obtain ⟨s,f,w,m,r⟩ := ih
    obtain ⟨t,h⟩ := atom_room w.1
    have u : index t = (n : Ordinal)+1 := by
      have e : Slice (K+1) (board t) := by
        have b : Window (K+1) t.val.val := by
          obtain ⟨z,a,k,_⟩ := Level.grow w
          obtain rfl : z = t := (typein_inj OmegaY.PTO.Before).mp (k.trans h.rank.symm)
          exact a
        exact Level.slice b
      have d := h.rank
      unfold index at m ⊢
      rw [← core,← core,e.rank,(Level.slice w).rank,m,mul_assoc,← opow_succ] at d
      exact (isNormal_opow one_lt_omega0).strictMono.injective ((isNormal_mul_right (Level.pos _)).strictMono.injective d)
    obtain ⟨z,a,k,_⟩ := Level.grow w
    obtain rfl : z = t := (typein_inj OmegaY.PTO.Before).mp (k.trans h.rank.symm)
    refine ⟨z,(cap (s.val.val,f)).2,a,by rw [Nat.cast_succ,u],?_⟩
    rw [h.raw];exact Range.cap r w.1

theorem interval {o : Ordinal.{0}} (n : ℕ) (b : J K * n ≤ o) (a : o < J K * n + ω) :
    Covered g K o := by
  have x : J K * n + (o - J K * n) = o := Ordinal.add_sub_cancel_of_le b
  have l := (isNormal_add_right (J K * n)).strictMono.lt_iff_lt.mp (x.trans_lt a)
  obtain ⟨m,h⟩ := Ordinal.lt_omega0.mp l
  rw [← x,h]
  exact (multiple g (finite g K m) ((natCast_lt_omega0 m).trans_le (Ordinal.le_mul_right _ (Jump.pos _))) n).1

theorem result (h : Window (K+1) s.val.val) (e : rho s = R x) (n : ℕ)
    (b : J K * n ≤ index s) (a : index s < J K * n + ω) :
    (run g).toOrdinary s.val.val = some x.val.val ∧ (run g).toWeak x.val.val = some s.val.val ∧
    EqualRank s.val.val x.val.val := covered g h e (interval g n b a)

end R5Global.Layers
