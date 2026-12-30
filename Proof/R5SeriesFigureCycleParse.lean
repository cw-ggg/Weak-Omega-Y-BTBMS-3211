import R5SeriesFigureCycleSide

/-! 部分程序。首个失配处读完内部指标后，由截点开始读双列组数、ε 迭代次数及额外指数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Series.Figure.Gate.Cycle.Side
open Fall (project four inject)
open Reader (pick chosen missed)
variable {K j r n : ℕ} {p q s t : Data} {δ : Bool}
variable {α : Type} [DecidableEq α] {v : Side α} {f : α → Option Data} {y : α}

def finish (v : Side α) (δ : Bool) (f : α → Option Data) (y : α) (j r : ℕ) (s : Data) : Option Data :=
  if ¬ Tight j r s ∧ v.key (crest s) = y then some (crest s) else
    let a := point s (v.stages y) (v.times y)
    if v.key a = y then some a
    else if v.size (v.key a) < v.size y then do
      let t ← f (v.back δ y)
      let p := project δ a t
      if t.2 < (four a).2 ∧ v.key p = y then some p else none
    else none

def port (v : Side α) (K : ℕ) (δ : Bool) (f : α → Option Data) (y : α) : Option Data :=
  let j := v.index y
  let p := v.head y
  if verify j p ∧ tierY p.1 = K then do
    let q ← f (v.body y)
    if q.2 < p.2 then v.finish δ f y j (All.first p.2 j) (pack j (All.first p.2 j) p q) else none
  else none

def power (v : Side α) (K : ℕ) (δ : Bool) (f : α → Option Data) (y : α) : Option Data :=
  let j := v.index y
  let p := v.roof y j
  if Zero.check K j p then do
    let q ← f (if δ then v.rise j y p else v.un j y)
    let s := inject δ j p q
    if q.2 < p.2 ∧ v.key s = y then some s else none
  else none

def step (v : Side α) (K : ℕ) (δ : Bool) (f : α → Option Data) (y : α) : Option Data :=
  pick (v.port K δ f y) fun _ => v.power K δ f y

def next (v : Side α) (K : ℕ) (f : α → Option Data) (y : α) : Option Data :=
  pick (v.toSide.inner K y) fun _ => pick (v.toSide.combine f y) fun _ => v.step K true f y

def parse (v : Side α) (K : ℕ) : ℕ → α → Option Data :=
  Nat.rec (motive:=fun _ => α → Option Data) (v.toSide.inner K) (fun _ => v.next K)

def inner (v : Side α) (K : ℕ) (y : α) := v.parse K (v.size y) y

def run (v : Side α) (y : α) :=
  let K := v.tier y
  pick (v.base y) fun _ => v.step K false (v.inner K) y

def Sound (v : Side α) (K : ℕ) (δ : Bool) (f : α → Option Data) :=
  ∀ {y p}, f y = some p → Shape K δ p ∧ v.key p = y

theorem finish_sound (h : Sound v K true f) (a : Roof K j r p) (g : 0 < r) (d : Shape K true q)
    (l : q.2 < p.2) (e : v.finish δ f y j r (pack j r p q) = some s) : Shape K δ s ∧ v.key s = y := by
  simp only [finish,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,and_false,
    or_false] at e
  rcases e with ⟨⟨u,m⟩,rfl⟩|⟨_,⟨m,rfl⟩|⟨_,_,t,u,⟨i,k⟩,rfl⟩⟩
  · exact ⟨.high a g d l u,m⟩
  · exact ⟨.row a g d l _ _,m⟩
  exact ⟨.lower a g d l (h u).1 i,k⟩

theorem port_sound (h : Sound v K true f) : Sound v K δ (v.port K δ f) := by
  intro y s e
  simp only [port,ite_eq_iff,bind,Option.bind_eq_some_iff,reduceCtorEq,and_false,or_false,verified] at e
  obtain ⟨⟨⟨k,r,b,g⟩,m⟩,q,d,l,u⟩ := e
  obtain rfl : k = K := b.good.tier.1.symm.trans m
  rw [b.public.1] at u
  exact finish_sound h b g (h d).1 l u

theorem power_sound (h : Sound v K true f) : Sound v K δ (v.power K δ f) := by
  intro y s e
  simp only [power,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,and_false,
    or_false,Zero.check_iff] at e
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
    · exact base_sound _ _ t
    rcases chosen t with b|b
    · exact combine_sound ih b
    exact step_sound ih b

theorem inner_sound (v : Side α) (K : ℕ) : Sound v K true (v.inner K) := fun {_ _} => sound v _ _

theorem run_sound (e : v.run y = some p) : (∃ K, Shape K false p) ∧ v.key p = y := by
  simp only [run] at e
  rcases chosen e with h|h
  · obtain ⟨⟨_,g⟩,m⟩ := (v.base_eq _ _).mp h;exact ⟨⟨_,.good g⟩,m⟩
  obtain ⟨d,u⟩ := step_sound (inner_sound v _) h;exact ⟨⟨_,d⟩,u⟩

end R5Series.Figure.Gate.Cycle.Side
