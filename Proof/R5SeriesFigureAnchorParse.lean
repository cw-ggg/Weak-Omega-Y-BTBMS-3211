import R5SeriesFigureAnchorParts

/-! 两侧以各自原始长度作递归深度限制，直接读出唯一切点。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Series.Figure.Gate.Reader
variable {α : Type} [DecidableEq α] {K j r i n : ℕ} {p q t : Data} {δ : Bool} {s : α}
    {v : Reader α} {f : α → Option Data}

def pick (a : Option Data) (b : Unit → Option Data) : Option Data :=
  match a with
  | some t => some t
  | none => b ()

theorem chosen {a : Option Data} {b : Unit → Option Data} (e : pick a b = some p) :
    a = some p ∨ b () = some p := by cases a <;> simp_all [pick]

theorem missed {a : Option Data} {b : Unit → Option Data} : pick a b = none ↔ a = none ∧ b () = none := by
  cases a <;> simp [pick]

def filter (K : ℕ) (s : Option Data) := s.filter (fun p => tierY p.1 == K)

def basic (v : Reader α) (K : ℕ) (δ : Bool) (s : α) : Option Data :=
  pick (filter K (v.base s)) fun _ =>
    if δ then
      if v.key (unit K) = s then some (unit K) else filter K (v.block s)
    else none

def more (v : Reader α) (f : α → Option Data) (δ : Bool) (s : α) : Option Data :=
  if δ && v.final s then do
    let p ← f (v.prev s)
    if v.key (bump p) = s then some (bump p) else none
  else none

def enter (v : Reader α) (K : ℕ) (f : α → Option Data) (s : α) : Option Data :=
  let j := v.index s
  let p := v.head s
  if verify j p ∧ tierY p.1 = K then do
    let q ← f (v.body s)
    let z := pack j (All.first p.2 j) p q
    if q.2 < p.2 ∧ v.key z = s then some z else none
  else none

def phase (v : Reader α) (K : ℕ) (f : α → Option Data) (δ : Bool) (s : α) : Option Data :=
  pick (v.basic K δ s) fun _ => pick (v.more f δ s) fun _ => v.enter K f s

def parse (v : Reader α) (K : ℕ) : ℕ → Bool → α → Option Data :=
  Nat.rec (motive:=fun _ => Bool → α → Option Data) (v.basic K) (fun _ f => v.phase K (f true))

def run (v : Reader α) (s : α) := v.parse (v.tier s) (v.size s) false s

def Correct (v : Reader α) (K : ℕ) (δ : Bool) (f : α → Option Data) :=
  ∀ {s p}, f s = some p → Piece K δ p ∧ v.key p = s

theorem basic_sound (v : Reader α) (K : ℕ) (δ : Bool) : v.Correct K δ (v.basic K δ) := by
  intro s p e
  rcases chosen e with t|t
  · simp only [filter,Option.filter_eq_some_iff,beq_iff_eq,v.base_eq] at t
    obtain ⟨⟨⟨k,a⟩,b⟩,f⟩ := t
    obtain rfl : k = K := a.tier.1.symm.trans f
    exact ⟨.good a,b⟩
  split at t
  case isFalse => contradiction
  rename_i h;subst δ
  split at t
  · next z => rw [← Option.some.inj t];exact ⟨.unit,z⟩
  simp only [filter,Option.filter_eq_some_iff,beq_iff_eq,v.block_eq] at t
  obtain ⟨⟨⟨k,a⟩,b⟩,f⟩ := t
  obtain rfl : k = K := a.inner.tier.symm.trans f
  exact ⟨.block a,b⟩

theorem more_sound (a : v.Correct K true f) : v.Correct K δ (v.more f δ) := by
  intro s p e
  simp only [more,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,and_false,
    or_false,Bool.and_eq_true] at e
  obtain ⟨⟨rfl,_⟩,q,d,k,rfl⟩ := e
  exact ⟨.succ (a d).1,k⟩

theorem enter_sound (a : v.Correct K true f) : v.Correct K δ (v.enter K f) := by
  intro s p e
  simp only [enter,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,and_false,
    or_false,verified] at e
  obtain ⟨⟨⟨k,r,b,h⟩,m⟩,q,d,⟨l,u⟩,rfl⟩ := e
  obtain rfl : k = K := b.good.tier.1.symm.trans m
  rw [b.public.1] at u ⊢
  exact ⟨.port b h (a d).1 l,u⟩

theorem sound (v : Reader α) (K n : ℕ) (δ : Bool) : v.Correct K δ (v.parse K n δ) := by
  induction n generalizing δ with
  | zero => exact v.basic_sound _ _
  | succ n ih =>
    intro s p e
    change v.phase K (v.parse K n true) δ s = _ at e
    rcases chosen e with t|t
    · exact v.basic_sound K δ t
    rcases chosen t with t|t
    · exact more_sound (ih true) t
    exact enter_sound (ih true) t

end R5Series.Figure.Gate.Reader
