import R5LayersRange

/-! 低层指数的统一接口。只需实秩公式，原始输入不带生成性证据。 -/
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

def Local (K : ℕ) (p : Data) := ∃ s x, p = raw s x ∧ rho s = Level.root K * ω ^ R x

structure Reader where
  readY : ℕ → List ℕ → Option Forest
  readB : ℕ → Forest → Option (List ℕ)
  inverse : ∀ k w f, readY k w = some f ↔ readB k f = some w
  sound : ∀ {k w f}, readY k w = some f → Local k (w,f)

def limit (K : ℕ) := [1,K+4,3]

def send (K : ℕ) (p : Data) : Data := (Tier.changeY (K+1) p.1,place (K+1) p.2)

theorem local_lt (a : Local K p) (h : p.1 < limit K) :
    ∃ s x, p = raw s x ∧ Slice K (board s) ∧ index s = R x ∧ R x < Y K := by
  obtain ⟨s,x,rfl,e⟩ := a
  have z : rho s < Y K := by rw [Y,less,R5PointWeak.y_values];exact h
  have b : R x < Y K := ((Ordinal.right_le_opow _ one_lt_omega0).trans
    (Ordinal.le_mul_right _ (Level.pos K))).trans_lt (e.symm.trans_lt z)
  obtain ⟨u,_,v,d⟩ := realize b
  obtain rfl : s = u := (typein_inj OmegaY.PTO.Before).mp (show rho s = rho u by
    unfold index at d;rw [e,← core,v.one.rank,d])
  exact ⟨s,x,rfl,v.one,d,b⟩

theorem transfer (a : Local K p) (h : p.1 < limit K) :
    EqualRank (send K p).1 (send K p).2 ∧ Window (K+1) (send K p).1 ∧
    (send K p).1 < ceiling K ∧ Tier.changeY K (send K p).1 = p.1 ∧ tierB (send K p).2 = K+1 := by
  obtain ⟨s,x,rfl,v,d,b⟩ := local_lt a h
  obtain ⟨t,w,e,r⟩ := attach v (d.trans_lt b)
  obtain ⟨y,u,k,q⟩ := Level.ordinary (K:=K+1) (x:=x) (b.trans (bound _))
  have m : rho t = R y := by
    have j := e.trans d;unfold index at j;rw [← core,(Level.slice w).rank,k,j]
  have j : OmegaY.Expansion.Dynamics.take s.val 2 = (OmegaY.PTO.root (K+2)).val := by
    apply OmegaY.Normalization.Scale.code_injective;rw [OmegaY.Normalization.Scale.code_take];exact v.base
  have f : s.val.val.take 2 = low K := congrArg Subtype.val j
  simp only [send,raw,← r,← u]
  refine ⟨⟨_,_,rfl,rfl,m⟩,w,(below w).mpr ((e.trans d).trans_lt b),?_,Level.tier q⟩
  rw [r,Tier.changeY,Tier.changeY,show (2:ℕ) = (low (K+1)).length from rfl,List.drop_left,← f]
  exact List.take_append_drop 2 _

variable (r : Reader) {w : List ℕ} {f : Forest}

def Step (p : Data) := ∃ K q, p = send K q ∧ q.1 < limit K ∧ r.readY K q.1 = some q.2

def forward (w : List ℕ) : Option Forest := do
  let K := tag w - 1
  let u := Tier.changeY K w
  if u < limit K ∧ Tier.changeY (K+1) u = w then
    let f ← r.readY K u
    some (place (K+1) f)
  else none

def backward (f : Forest) : Option (List ℕ) := do
  let K := tierB f - 1
  let u ← r.readB K (unplace f)
  if u < limit K ∧ place (K+1) (unplace f) = f then some (Tier.changeY (K+1) u) else none

theorem fwd : forward r w = some f ↔ Step r (w,f) := by
  constructor
  · unfold forward;dsimp only;split
    · next a =>
      intro h
      obtain ⟨b,e,k⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨_,(Tier.changeY (tag w-1) w,b),Prod.ext a.2.symm (Option.some.inj k).symm,a.1,e⟩
    simp
  rintro ⟨K,q,d,l,h⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj d
  obtain ⟨_,_,_,y,_⟩ := transfer (p:=q) (r.sound h) l
  change forward r (send K q).1 = some (send K q).2
  have k : tag (send K q).1 = K+1 := Tier.tag_change _ _
  unfold forward;dsimp only;rw [k,Nat.add_sub_cancel,y,if_pos ⟨l,rfl⟩,h];rfl

theorem back : backward r f = some w ↔ Step r (w,f) := by
  constructor
  · intro h
    obtain ⟨u,e,k⟩ := Option.bind_eq_some_iff.mp h
    split at k
    · next a => exact ⟨_,(u,unplace f),Prod.ext (Option.some.inj k).symm a.2.symm,a.1,(r.inverse _ _ _).mpr e⟩
    contradiction
  rintro ⟨K,q,d,l,h⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj d
  obtain ⟨_,_,_,_,b⟩ := transfer (p:=q) (r.sound h) l
  change backward r (send K q).2 = some (send K q).1
  unfold backward;dsimp only;rw [b,Nat.add_sub_cancel]
  simp [send,Level.recover,(r.inverse _ _ _).mp h,l]

def lift : Translation where
  toOrdinary := forward r
  toWeak := backward r
  inverse _ _ := (fwd r).trans (back r).symm
  sound := by
    intro w f h
    obtain ⟨_,q,e,l,b⟩ := (fwd r).mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (transfer (p:=q) (r.sound b) l).1

end R5Global.Layers
