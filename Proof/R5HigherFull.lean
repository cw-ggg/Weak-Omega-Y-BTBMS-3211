import R5HigherFill

/-! 从固定指数的单点证明到覆盖局部指数的整个初段。 -/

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
variable (g : Translation) {o l : Ordinal.{0}}

def Covered (K : ℕ) (o : Ordinal.{0}) := ∃ s : GeneratedExpr, ∃ f : Forest,
    Window (K+1) s.val.val ∧ index s = o ∧ Range g (s.val.val,f)

def Full (K : ℕ) (o : Ordinal.{0}) := ∀ a, a < o → Covered g K a

theorem covered (a : Window (K+1) s.val.val) (e : rho s = R x) (h : Covered g K (index s)) :
    Range g (raw s x) := by
  obtain ⟨t,f,w,z,r⟩ := h
  obtain rfl := Level.unique a w z.symm
  have d : f = x.val.val := ((rank g r).identify (show EqualRank s.val.val x.val.val from
    ⟨_,_,rfl,rfl,e⟩)).mp rfl
  subst f;exact r

theorem match_iff (a : Short K (raw s x)) : Covered g K (R x) ↔ Range g (send K (raw s x)) := by
  obtain ⟨e,b,_⟩ := raised a
  obtain ⟨t,y,i,j,h⟩ := e
  rw [← i] at b
  obtain ⟨z,k,_,u⟩ := Level.paired b h
  obtain rfl : z = x := Subtype.ext (Subtype.ext (u.symm.trans ((congrArg unplace j).trans (Level.recover _ _))))
  have d : raw t y = send K (raw s z) := Prod.ext i j
  rw [← d]
  exact ⟨fun w => covered g b h (by unfold index;rw [← k];exact w),fun r => ⟨_,_,b,k.symm,r⟩⟩

theorem finite (K n : ℕ) : Covered g K n := by
  obtain ⟨s,f,v,d,r⟩ := Layers.finite g K n
  exact ⟨s,f,v,d,inherit_range _ r⟩

theorem all_iff (h : o ≤ M K) : Full g K o ↔ All g K o := by
  constructor
  · rintro b p ⟨s,x,rfl,d,u⟩;exact (match_iff g d).mp (b _ u)
  intro b a u
  rcases (show 0 ≤ a from bot_le).eq_or_lt with e|e
  · rw [← e];simpa using finite g K 0
  obtain ⟨s,x,rfl,d⟩ := Short.exists K e (u.trans_le h)
  exact (match_iff g d).mpr (b _ ⟨_,_,rfl,d,u⟩)

theorem above_five (K : ℕ) : Five K * ω ≤ M K := Nested.upper (bound K).2 (Ord.Vfixed (K+1) 1)

theorem jump (K : ℕ) : J K < Five K * ω := by
  have j : J K < J K * ω := by simpa using (isNormal_mul_right (Jump.pos K)).strictMono one_lt_omega0
  have l : Five K < Five K * ω := by
    simpa using (isNormal_mul_right (five_form K).short.1.info.1).strictMono one_lt_omega0
  exact j.trans ((bound _).1.trans l)

theorem full_iff (K : ℕ) : Full g K (Five K * ω) ↔ Full g K (J K) := by
  refine ⟨fun a o l => a _ (l.trans (jump _)),fun a => ?_⟩
  exact (all_iff g (above_five K)).mpr (fill g ((all_iff g (aboveJ K).le).mp a))

theorem closed (K : ℕ) : Figure.Gate.Zero.Closed K (fun p => Range g (send K p)) :=
  ⟨fun a => .form (.good a),fun a b l h u => .plus a b l h u,fun a b l h => .plug a b l h⟩

theorem to_eight (K : ℕ) : Full g K (M K) ↔ ∀ p, Short K p → Range g (send K p) := by
  rw [all_iff g le_rfl];unfold All
  refine ⟨fun h p a => ?_,fun h p b => h p b.short⟩
  obtain ⟨s,x,rfl,d⟩ := Figure.Gate.Zero.real a
  exact h _ ⟨_,_,rfl,d,(Figure.Nest.rank_lt _ _).mpr d.2⟩

theorem fullB (K : ℕ) : Full g K (M K) ↔
    Full g K (J K) ∧ ∀ (s : GeneratedExpr) (x : Cut), Short K (raw s x) → Five K * ω ≤ R x →
      MissB K x.val.val → Range g (send K (raw s x)) := by
  constructor
  · exact fun h => ⟨fun o l => h _ (l.trans (aboveJ _)),fun _ _ d _ _ => (to_eight g K).mp h _ d⟩
  rintro ⟨a,b⟩
  rw [to_eight,Figure.Gate.Zero.fullB (closed g K)]
  intro p d c
  obtain ⟨s,x,rfl,t⟩ := Figure.Gate.Zero.real d
  rcases lt_or_ge (R x) (Five K * ω) with u|u
  · exact (match_iff g t).mp ((full_iff g K).mpr a _ u)
  cases m : ordinary.inner K x.val.val with
  | none => exact b _ _ t u ⟨c,m⟩
  | some q => exact .form ((Figure.Gate.Zero.ordinary_success t).mp (by change (ordinary.inner K x.val.val).isSome;rw [m];rfl))

end R5Global.Layers.Higher
