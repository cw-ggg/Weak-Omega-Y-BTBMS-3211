import R5LayersJoin

/-! 识别前置低层 J 的一步，以及只按首两列识别高位种子的直接算法。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Global.Layers
open R5Translator (Translation EqualRank)
open R5Series.Figure (Data tierB)
open R5Global.Power (tag low)
open BTBMS (Forest)
variable (g : Translation) {w : List ℕ} {f : Forest}

namespace Jump

def Step (p : Data) := ∃ K q, p = add K q ∧ Fits K q.1 ∧ g.toOrdinary q.1 = some q.2

def forward (w : List ℕ) : Option Forest := do
  let K := tag w-1
  let u := undoY K w
  if Fits K u ∧ addY K u = w then
    let x ← g.toOrdinary u
    some (addB K x)
  else none

def backward (f : Forest) : Option (List ℕ) := do
  let K := tierB f-1
  let x := undoB K f
  if addB K x = f then
    let u ← g.toWeak x
    if Fits K u then some (addY K u) else none
  else none

theorem fwd : forward g w = some f ↔ Step g (w,f) := by
  constructor
  · unfold forward;dsimp only;split
    · next a =>
      intro h
      obtain ⟨b,e,k⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨_,(undoY (tag w-1) w,b),Prod.ext a.2.symm (Option.some.inj k).symm,a.1,e⟩
    simp
  rintro ⟨K,q,d,l,h⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj d
  obtain ⟨e,u⟩ := sound (p:=q) (g.sound h) l
  change forward g (add K q).1 = some (add K q).2
  have k := (tags e u.1.1).1
  have y := (undo (p:=q) (g.sound h) l).1
  unfold forward;dsimp only;rw [k,Nat.add_sub_cancel];change undoY K (add K q).1 = _ at y
  rw [y,if_pos ⟨l,rfl⟩,h];rfl

theorem back : backward g f = some w ↔ Step g (w,f) := by
  constructor
  · unfold backward;dsimp only;split
    · next a =>
      intro h
      obtain ⟨u,e,k⟩ := Option.bind_eq_some_iff.mp h
      split at k
      · next b => exact ⟨_,(u,undoB (tierB f-1) f),Prod.ext (Option.some.inj k).symm a.symm,b,
          (g.inverse _ _).mpr e⟩
      contradiction
    simp
  rintro ⟨K,q,d,l,h⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj d
  obtain ⟨e,u⟩ := sound (p:=q) (g.sound h) l
  change backward g (add K q).2 = some (add K q).1
  have k := (tags e u.1.1).2.1
  have y := (undo (p:=q) (g.sound h) l).2
  unfold backward;dsimp only;rw [k,Nat.add_sub_cancel];change undoB K (add K q).2 = _ at y
  rw [y,(g.inverse _ _).mp h];simp [l,add]

def step : Translation where
  toOrdinary := forward g
  toWeak := backward g
  inverse _ _ := (fwd g).trans (back g).symm
  sound := by
    intro w f d
    obtain ⟨_,a,e,l,h⟩ := (fwd g).mp d
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (sound (p:=a) (g.sound h) l).1

end Jump

def readSeed (w : List ℕ) := if w = low (tag w) then some (R5TriProbe.L (tag w+1)) else none

def backSeed (x : Forest) := if x = R5TriProbe.L (tierB x+1) then some (low (tierB x)) else none

theorem seedY : readSeed w = some f ↔ ∃ K, (w,f) = stamp K := by
  constructor
  · unfold readSeed;split
    · next a => exact fun h => ⟨tag w,Prod.ext a (Option.some.inj h).symm⟩
    simp
  rintro ⟨k,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  change readSeed (stamp k).1 = some (stamp k).2
  rw [readSeed,Exponents.tag_stamp,if_pos (show (stamp k).1 = low k from rfl)];rfl

theorem seedB : backSeed f = some w ↔ ∃ K, (w,f) = stamp K := by
  constructor
  · unfold backSeed;split
    · next a => exact fun h => ⟨tierB f,Prod.ext (Option.some.inj h).symm a⟩
    simp
  rintro ⟨k,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  change backSeed (stamp k).2 = some (stamp k).1
  have a := (Exponents.wide (p:=stamp k) (Exponents.stamp_rank k) (Exponents.stamp_window k)).2.2.2.2
  rw [backSeed,a,if_pos (show (stamp k).2 = R5TriProbe.L (k+1) from rfl)];rfl

def direct : Translation where
  toOrdinary := readSeed
  toWeak := backSeed
  inverse _ _ := seedY.trans seedB.symm
  sound := by
    intro w f h
    obtain ⟨k,e⟩ := seedY.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e;exact Exponents.stamp_rank k

theorem same : direct = seeds.toTranslation := by
  have a : readSeed = R5Global.seedY := by
    funext w;exact Option.ext fun f => seedY.trans (seed_graph w f).symm
  have b : backSeed = R5Global.seedB := by
    funext f;exact Option.ext fun w => seedB.trans ((seed_graph w f).symm.trans (seed_inverse w f))
  unfold direct;congr 1

def start := (Power.start g).merge direct

theorem start_eq : start g = Exponents.start g := by rw [start,same];rfl

end R5Global.Layers
