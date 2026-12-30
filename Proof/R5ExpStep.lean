import R5ExpRead

/-! 单次局部加法的两个可执行方向及无条件精确成功图。 -/
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace R5Global.Exponents
open R5Series.Figure (Data tierB)
open R5Global.Power (tag)
open R5Translator (Translation EqualRank)
open BTBMS (Forest)
variable (g : Translation) {w : List ℕ} {f : Forest} {p q : Data}

def Step (p : Data) := ∃ a b : Data, p = put a b ∧ Fits a.1 b.1 ∧
    g.toOrdinary a.1 = some a.2 ∧ g.toOrdinary b.1 = some b.2

def forward (w : List ℕ) : Option Forest := do
  let (u,v) := readY w
  if Fits u v ∧ putY u v = w then
    let x ← g.toOrdinary u
    let y ← g.toOrdinary v
    some (putB (tag u) x y)
  else none

def backward (f : Forest) : Option (List ℕ) := do
  let (x,y) := readB f
  if putB (tierB f) x y = f then
    let u ← g.toWeak x
    let v ← g.toWeak y
    if Fits u v ∧ tag u = tierB f then some (putY u v) else none
  else none

theorem fwd : forward g w = some f ↔ Step g (w,f) := by
  constructor
  · unfold forward
    obtain ⟨u,v,k⟩ : ∃ u v, readY w = (u,v) := ⟨_,_,rfl⟩
    rw [k];dsimp only;split
    · next h =>
      intro e
      obtain ⟨x,m,r⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨y,n,t⟩ := Option.bind_eq_some_iff.mp r
      exact ⟨(u,x),(v,y),Prod.ext h.2.symm (Option.some.inj t).symm,h.1,m,n⟩
    simp
  rintro ⟨a,b,d,h,m,n⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj d
  have k := splitY (p:=a) (q:=b) (g.sound m) (g.sound n) h
  dsimp only [put] at k
  unfold forward;rw [k];dsimp only
  rw [if_pos ⟨h,rfl⟩,m];simp [n]

theorem back : backward g f = some w ↔ Step g (w,f) := by
  constructor
  · unfold backward
    obtain ⟨x,y,k⟩ : ∃ x y, readB f = (x,y) := ⟨_,_,rfl⟩
    rw [k];dsimp only;split
    · next h =>
      intro e
      obtain ⟨u,m,r⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨v,n,t⟩ := Option.bind_eq_some_iff.mp r
      split at t
      · next l =>
        rw [← l.2] at h
        exact ⟨(u,x),(v,y),Prod.ext (Option.some.inj t).symm h.symm,l.1,(g.inverse _ _).mpr m,(g.inverse _ _).mpr n⟩
      contradiction
    simp
  rintro ⟨a,b,d,h,m,n⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj d
  have k := splitB (p:=a) (q:=b) (g.sound m) (g.sound n) h
  have z := sound (p:=a) (q:=b) (g.sound m) (g.sound n) h
  have r := (wide (p:=put a b) z.1 z.2.1).2.2.2.2
  dsimp only [put] at k r
  unfold backward;rw [k];dsimp only
  rw [r,if_pos rfl,(g.inverse _ _).mp m];simp [(g.inverse _ _).mp n,h]

def step : Translation where
  toOrdinary := forward g
  toWeak := backward g
  inverse _ _ := (fwd g).trans (back g).symm
  sound := by
    intro w f d
    obtain ⟨a,b,e,l,h,k⟩ := (fwd g).mp d
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (sound (p:=a) (q:=b) (g.sound h) (g.sound k) l).1

end R5Global.Exponents
