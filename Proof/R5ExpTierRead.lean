import R5ExpTier

/-! 由给定数据唯一读回前一层，无需枚举高度。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Global.Exponents.Tier
open R5Translator (Translation EqualRank)
open R5Series.Figure (Data tierB)
open R5Global.Power (tag Can)
open BTBMS (Forest)
variable (g : Translation) {w : List ℕ} {f : Forest}

def Step (p : Data) := ∃ q, p = move q ∧ Can q.1 ∧ g.toOrdinary q.1 = some q.2

def forward (w : List ℕ) : Option Forest := do
  let u := changeY (tag w-1) w
  if Can u ∧ changeY (tag u+1) u = w then
    let x ← g.toOrdinary u
    some (changeB (tag u+1) x)
  else none

def backward (f : Forest) : Option (List ℕ) := do
  let x := changeB (tierB f-1) f
  if tierB f = 0 then none else
    let u ← g.toWeak x
    if Can u ∧ changeB (tag u+1) x = f then some (changeY (tag u+1) u) else none

theorem fwd : forward g w = some f ↔ Step g (w,f) := by
  constructor
  · unfold forward;dsimp only;split
    · next a =>
      intro h
      obtain ⟨b,e,k⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨(changeY (tag w-1) w,b),Prod.ext a.2.symm (Option.some.inj k).symm,a.1,e⟩
    simp
  rintro ⟨a,d,h,m⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj d
  change forward g (move a).1 = some (move a).2
  unfold forward;dsimp only
  rw [downY (g.sound m) h,if_pos ⟨h,rfl⟩,m];rfl

theorem back : backward g f = some w ↔ Step g (w,f) := by
  constructor
  · unfold backward;dsimp only;split
    · simp
    intro e
    obtain ⟨u,r,k⟩ := Option.bind_eq_some_iff.mp e
    split at k
    · next a =>
      exact ⟨(u,changeB (tierB f-1) f),Prod.ext (Option.some.inj k).symm a.2.symm,a.1,
        (g.inverse _ _).mpr r⟩
    contradiction
  rintro ⟨a,d,h,m⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj d
  change backward g (move a).2 = some (move a).1
  unfold backward;dsimp only
  rw [downB (g.sound m) h,tier_up (g.sound m) h,if_neg (Nat.succ_ne_zero _),(g.inverse _ _).mp m]
  simp [h,move]

def step : Translation where
  toOrdinary := forward g
  toWeak := backward g
  inverse _ _ := (fwd g).trans (back g).symm
  sound := by
    intro w f d
    obtain ⟨a,e,l,h⟩ := (fwd g).mp d
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (sound (p:=a) (g.sound h) l).1

end R5Global.Exponents.Tier
