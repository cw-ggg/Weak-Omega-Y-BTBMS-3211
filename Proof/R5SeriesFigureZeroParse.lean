import R5SeriesFigureZeroReader

/-! 显式长度递归。每次读入同根双头或单出口都重建校验完整输入。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Series.Figure.Gate.Zero.Side
open Reader (pick chosen missed)
variable {α : Type} [DecidableEq α] {K j r n : ℕ} {p q : Data} {s : α} {f : α → Option Data} {v : Side α}

def basic (v : Side α) (K : ℕ) (s : α) :=
  (v.toReader.parse K (v.size s) true s).filter (fun p => decide (Clean p.1))

def combine (v : Side α) (f : α → Option Data) (s : α) : Option Data :=
  let (x,y) := v.parts s
  if v.size x < v.size s ∧ v.size y < v.size s then do
    let p ← f x
    let q ← f y
    if Fits p q ∧ v.key (add p q) = s then some (add p q) else none
  else none

def power (v : Side α) (K : ℕ) (f : α → Option Data) (s : α) : Option Data :=
  let j := v.index s
  let p := v.roof s j
  if check K j p then do
    let q ← f (v.rise j s p)
    let t := pack j 0 p q
    if q.2 < p.2 ∧ v.key t = s then some t else none
  else none

def next (v : Side α) (K : ℕ) (f : α → Option Data) (s : α) : Option Data :=
  pick (v.combine f s) fun _ => pick (v.basic K s) fun _ =>
    pick (v.toReader.enter K f s) fun _ => v.power K f s

def parse (v : Side α) (K : ℕ) : ℕ → α → Option Data :=
  Nat.rec (motive:=fun _ => α → Option Data) (v.basic K) (fun _ => v.next K)

def inner (v : Side α) (K : ℕ) (s : α) := v.parse K (v.size s) s

def out (v : Side α) (K : ℕ) (s : α) : Option Data :=
  let j := v.index s
  let p := v.roof s j
  if check K j p then do
    let q ← v.inner K (v.un j s)
    let t := whole j p q
    if q.2 < p.2 ∧ v.key t = s then some t else none
  else none

def run (v : Side α) (s : α) : Option Data :=
  let K := v.tier s
  pick (v.base s) fun _ => pick (v.toReader.enter K (v.inner K) s) fun _ => v.out K s

def Sound (v : Side α) (K : ℕ) (f : α → Option Data) :=
  ∀ {s p}, f s = some p → Form K p ∧ v.key p = s

theorem basic_iff (v : Side α) (K : ℕ) (s : α) (p : Data) : v.basic K s = some p ↔
    (Piece K true p ∧ v.key p = s) ∧ Clean p.1 := by
  rw [basic,Option.filter_eq_some_iff,v.toReader.inner_graph,decide_eq_true_eq]

theorem basic_sound (v : Side α) (K : ℕ) : Sound v K (v.basic K) := by
  intro s p h;obtain ⟨⟨d,e⟩,c⟩ := (basic_iff _ _ _ _).mp h;exact ⟨.base d c,e⟩

theorem combine_sound (a : Sound v K f) : Sound v K (v.combine f) := by
  intro s p e
  simp only [combine,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,and_false,
    or_false] at e
  obtain ⟨_,q,h,t,d,⟨l,u⟩,rfl⟩ := e
  exact ⟨.plus (a h).1 (a d).1 l,u⟩

theorem port_sound (a : Sound v K f) (e : v.toReader.enter K f s = some p) :
    (Form K p ∧ Top K p) ∧ v.key p = s := by
  simp only [Reader.enter,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,and_false,
    or_false,verified] at e
  obtain ⟨⟨⟨k,r,b,h⟩,m⟩,q,d,⟨l,u⟩,rfl⟩ := e
  obtain rfl : k = K := b.good.tier.1.symm.trans m
  rw [b.public.1] at u ⊢
  exact ⟨⟨.port b h (a d).1 l,.port b h (a d).1 l⟩,u⟩

theorem power_sound (a : Sound v K f) : Sound v K (v.power K f) := by
  intro s p e
  simp only [power,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,and_false,
    or_false,check_iff] at e
  obtain ⟨b,q,d,⟨l,u⟩,rfl⟩ := e
  exact ⟨.power b (a d).1 l,u⟩

theorem sound (v : Side α) (K n : ℕ) : Sound v K (v.parse K n) := by
  induction n with
  | zero => exact basic_sound _ _
  | succ n ih =>
    intro s p e
    change v.next K (v.parse K n) s = _ at e
    rcases chosen e with t|t
    · exact combine_sound ih t
    rcases chosen t with h|h
    · exact basic_sound _ _ h
    rcases chosen h with b|b
    · have r := port_sound ih b;exact ⟨r.1.1,r.2⟩
    exact power_sound ih b

theorem inner_sound (v : Side α) (K : ℕ) : Sound v K (v.inner K) := fun {_ _} => sound v _ _

theorem out_sound (e : v.out K s = some p) : Top K p ∧ v.key p = s := by
  simp only [out,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,and_false,
    or_false,check_iff] at e
  obtain ⟨b,q,d,⟨l,u⟩,rfl⟩ := e
  exact ⟨.power b ((inner_sound v K) d).1 l,u⟩

theorem run_sound (e : v.run s = some p) : (∃ K, Top K p) ∧ v.key p = s := by
  simp only [run] at e
  rcases chosen e with h|h
  · obtain ⟨⟨_,g⟩,m⟩ := (v.base_eq _ _).mp h;exact ⟨⟨_,.good g⟩,m⟩
  rcases chosen h with u|u
  · have r := port_sound (inner_sound v _) u;exact ⟨⟨_,r.1.2⟩,r.2⟩
  exact ⟨⟨_,(out_sound u).1⟩,(out_sound u).2⟩

end R5Series.Figure.Gate.Zero.Side
