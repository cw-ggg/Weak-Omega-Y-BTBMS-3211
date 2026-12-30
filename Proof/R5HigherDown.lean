import R5HigherReader

/-! 逐层运输。读整秩程序的一个短正指数，输入左右只需相应的一侧。 -/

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

theorem height (K : ℕ) : (Ord.V (K+1) 2).val.val = Ladder.top 8 K := Ladder.top_val 8 K

theorem first (v : Window (K+1) s.val.val) : low (K+1) < s.val.val ↔ 0 < index s := by
  have a := Exponents.stamp_window (K+1)
  let t := OmegaY.PTO.root (K+1+2)
  have d : index t = 0 := wt_empty (base_size _).le
  change t.val.val < s.val.val ↔ _
  unfold index at d ⊢;rw [← R5Global.less,Level.equal (s:=t) a v,d]

def Check (K : ℕ) (p : Data) := Window (K+1) p.1 ∧ low (K+1) < p.1 ∧ unplace p.2 < Ladder.top 8 K
instance (K : ℕ) (p : Data) : Decidable (Check K p) := by unfold Check Window Atom;infer_instance

theorem check_iff (e : rho s = R x) : Check K (raw s x) ↔
    Window (K+1) s.val.val ∧ 0 < index s ∧ index s < M K := by
  unfold Check
  apply and_congr_right
  intro h
  obtain ⟨u,m,_,z⟩ := Level.paired h e
  change low (K+1) < s.val.val ∧ unplace x.val.val < _ ↔ _
  rw [first h,z,← height,← Figure.Nest.rank_lt,m]

theorem check (a : Short K p) : Check K (send K p) := by
  obtain ⟨s,x,e,f,d⟩ := (raised a).1
  have t : raw s x = send K p := Prod.ext e f
  have v := (raised a).2.1;rw [← t] at v ⊢
  exact (check_iff d).mpr ⟨v,index_at v t a⟩

theorem extract (d : EqualRank p.1 p.2) (b : Check K p) :
    Short K (takeDown K p) ∧ p = send K (takeDown K p) := by
  obtain ⟨s,x,e,f,m⟩ := d
  obtain rfl : p = raw s x := Prod.ext e.symm f.symm
  obtain ⟨u,h,l⟩ := (check_iff m).mp b
  exact reduce u m h l

variable (g : Translation)

def Used (K : ℕ) (p : Data) := Short K p ∧ g.toOrdinary (send K p).1 = some (send K p).2

def downY (K : ℕ) (w : List ℕ) : Option Data := do
  let u := changeY (K+1) w
  let x ← g.toOrdinary u
  if Check K (u,x) ∧ changeY K u = w then some (takeDown K (u,x)) else none

def downB (K : ℕ) (x : Forest) : Option Data := do
  let f := place (K+1) x
  let u ← g.toWeak f
  if Check K (u,f) then some (takeDown K (u,f)) else none

theorem downY_iff : downY g K w = some p ↔ Used g K p ∧ p.1 = w := by
  constructor
  · intro h
    obtain ⟨x,m,t⟩ := Option.bind_eq_some_iff.mp h
    split at t
    · next b =>
      obtain rfl := Option.some.inj t
      obtain ⟨a,z⟩ := extract (p:=(changeY (K+1) w,x)) (g.sound m) b.1
      exact ⟨⟨a,by rw [← z];exact m⟩,b.2⟩
    contradiction
  rintro ⟨⟨a,b⟩,rfl⟩
  exact Option.bind_eq_some_iff.mpr ⟨_,b,by rw [if_pos ⟨check a,(raised a).2.2.1⟩];exact congrArg some (undo a)⟩

theorem downB_iff : downB g K f = some p ↔ Used g K p ∧ p.2 = f := by
  constructor
  · intro h
    obtain ⟨u,m,t⟩ := Option.bind_eq_some_iff.mp h
    split at t
    · next b =>
      obtain rfl := Option.some.inj t
      obtain ⟨a,z⟩ := extract (p:=(u,place (K+1) f)) (g.sound ((g.inverse _ _).mpr m)) b
      exact ⟨⟨a,by rw [← z];exact (g.inverse _ _).mpr m⟩,Level.recover _ _⟩
    contradiction
  rintro ⟨⟨a,b⟩,rfl⟩
  exact Option.bind_eq_some_iff.mpr ⟨_,(g.inverse _ _).mp b,by exact (if_pos (check a)).trans (congrArg some (undo a))⟩

end R5Global.Layers.Higher
