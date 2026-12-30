import R5SeriesFigureArchRoute

/-! 两种模式的主递归以及所有命中的可靠性。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}
namespace Side
open Fall (inject)
open Reader (pick chosen missed)
variable {α : Type} [DecidableEq α] {v : Side α} {f : α → Option Data} {y : α}

def load (v : Side α) (δ : Bool) (f : α → Option Data) (y : α) (j r : ℕ) (p q : Data) : Option Data :=
  let s := pack j r p q
  if ¬ Near j r p ∧ v.key (peak s) = y then some (peak s)
  else v.path δ f y (v.size y) s (boundAt j r p q)
def port (v : Side α) (K : ℕ) (δ : Bool) (f : α → Option Data) (y : α) : Option Data :=
  let j := v.index y
  let p := v.head y
  if Batch.positive j p ∧ tierY p.1 = K then do
    let q ← f (v.body y)
    if q.2 < p.2 then v.load δ f y j (All.first p.2 j) p q else none
  else none

def power (v : Side α) (K : ℕ) (δ : Bool) (f : α → Option Data) (y : α) : Option Data :=
  let j := v.index y
  let p := v.roof y j
  if Batch.zero K j p then do
    let q ← f (if δ then v.rise j y p else v.un j y)
    let s := inject δ j p q
    if q.2 < p.2 ∧ v.key s = y then some s else none
  else none

def step (v : Side α) (K : ℕ) (δ : Bool) (f : α → Option Data) (y : α) : Option Data :=
  pick (v.port K δ f y) fun _ => v.power K δ f y

def next (v : Side α) (K : ℕ) (f : α → Option Data) (y : α) : Option Data :=
  pick (v.toSide.combine f y) fun _ => pick (v.step K true f y) fun _ => v.toSide.inner K y

def parse (v : Side α) (K : ℕ) : ℕ → α → Option Data :=
  Nat.rec (motive:=fun _ => α → Option Data) (v.toSide.inner K) (fun _ => v.next K)

def inner (v : Side α) (K : ℕ) (y : α) := v.parse K (v.size y) y

def run (v : Side α) (y : α) :=
  let K := v.tier y
  pick (v.base y) fun _ => v.step K false (v.inner K) y

theorem load_sound (h : Sound v K true f) (a : Roof K j r p) (g : 0 < r) (d : Shape K true q)
    (l : q.2 < p.2) (e : v.load δ f y j r p q = some s) : Shape K δ s ∧ v.key s = y := by
  simp only [load,ite_eq_iff,Option.some.injEq] at e
  rcases e with ⟨⟨u,m⟩,rfl⟩|⟨_,e⟩
  · exact ⟨.high a g d l u,m⟩
  obtain ⟨u,m⟩ := path_sound h e;exact ⟨route_shape a g d l u,m⟩

theorem port_sound (h : Sound v K true f) : Sound v K δ (v.port K δ f) := by
  intro y s e
  simp only [port,ite_eq_iff,bind,Option.bind_eq_some_iff,reduceCtorEq,and_false,or_false,Batch.positive_eq,verified] at e
  obtain ⟨⟨⟨k,r,b,g⟩,m⟩,q,d,l,u⟩ := e
  obtain rfl : k = K := b.good.tier.1.symm.trans m
  rw [b.public.1] at u
  exact load_sound h b g (h d).1 l u

theorem power_sound (h : Sound v K true f) : Sound v K δ (v.power K δ f) := by
  intro y s e
  simp only [power,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,and_false,
    or_false,Batch.zero_eq,Zero.check_iff] at e
  obtain ⟨b,q,d,⟨l,u⟩,rfl⟩ := e
  exact ⟨.power b (h d).1 l,u⟩

theorem step_sound (h : Sound v K true f) : Sound v K δ (v.step K δ f) := by
  intro y s e;rcases chosen e with m|m
  · exact port_sound h m
  exact power_sound h m

theorem combine_sound (a : Sound v K true f) : Sound v K true (v.toSide.combine f) := by
  intro y p e
  simp only [Zero.Side.combine,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,and_false,
    or_false] at e
  obtain ⟨_,q,h,t,d,⟨l,u⟩,rfl⟩ := e
  exact ⟨.plus (a h).1 (a d).1 l,u⟩

theorem base_sound (v : Side α) (K : ℕ) : Sound v K true (v.toSide.inner K) := by
  intro y p e;obtain ⟨d,m⟩ := v.toSide.inner_sound K e;exact ⟨.base d,m⟩

theorem sound (v : Side α) (K n : ℕ) : Sound v K true (v.parse K n) := by
  induction n with
  | zero => exact base_sound _ _
  | succ n ih =>
    intro y p e
    change v.next K (v.parse K n) y = _ at e
    rcases chosen e with t|t
    · exact combine_sound ih t
    rcases chosen t with b|b
    · exact step_sound ih b
    exact base_sound _ _ b

theorem inner_sound (v : Side α) (K : ℕ) : Sound v K true (v.inner K) := fun {_ _} => sound v _ _

theorem run_sound (e : v.run y = some p) : (∃ K, Shape K false p) ∧ v.key p = y := by
  simp only [run] at e
  rcases chosen e with h|h
  · obtain ⟨⟨_,g⟩,m⟩ := (v.base_eq _ _).mp h;exact ⟨⟨_,.good g⟩,m⟩
  obtain ⟨d,u⟩ := step_sound (inner_sound v _) h;exact ⟨⟨_,d⟩,u⟩

end Side
end R5Series.Figure.Gate.Arch
