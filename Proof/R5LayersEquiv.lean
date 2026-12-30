import R5LayersTransfer

/-! 低层求指数与高层区间互译在两个方向的逐点等价。 -/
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


theorem low_bound (a : Slice K (board s)) (l : index s < Y K) : s.val.val < limit K := by
  have m : 1 ≤ K+2 := by omega
  rw [cofinal m] at l
  obtain ⟨n,h⟩ := Ordinal.lt_iSup_iff.mp l
  have e := (isNormal_mul_right (Level.pos K)).strictMono ((isNormal_opow one_lt_omega0).strictMono h)
  have b : rho s < Y K := by
    rw [← core,a.rank,Y,← core]
    rw [← (low_slice m (n+1)).rank] at e
    exact e.trans (lt_wt (term_step (py _ m) (y_size _) (by decide) _))
  rw [Y,less,R5PointWeak.y_values] at b;exact b

theorem lower (a : Window (K+1) t.val.val) (l : t.val.val < ceiling K) (e : rho t = R x) :
    ∃ q, Local K q ∧ q.1 < limit K ∧ raw t x = send K q := by
  obtain ⟨s,u,v,d⟩ := realize ((below a).mp l)
  obtain rfl := identify v.two (Level.slice a) (v.rank.symm.trans d)
  obtain ⟨y,h,b,_⟩ := Level.paired a e
  refine ⟨raw s y,⟨_,_,rfl,?_⟩,low_bound v.one (d.trans_lt ((below a).mp l)),
    Prod.ext (Tier.raw a v.words) b⟩
  change R y = index u at h
  unfold index at d h;rw [← core,v.one.rank,d,h]

theorem equiv (r : Reader) (a : Window (K+1) t.val.val) (l : t.val.val < ceiling K) (e : rho t = R x) :
    (lift r).toOrdinary t.val.val = some x.val.val ↔
    r.readY K (Tier.changeY K t.val.val) = some (unplace x.val.val) := by
  obtain ⟨q,b,h,u⟩ := lower a l e
  have d := (transfer b h).2.2.2.1
  have y : t.val.val = (send K q).1 := congrArg Prod.fst u
  have f : x.val.val = (send K q).2 := congrArg Prod.snd u
  rw [y,f,d,show unplace (send K q).2 = q.2 from Level.recover _ _]
  constructor
  · change forward r (send K q).1 = some (send K q).2 → _
    have z : tag (send K q).1 = K+1 := Tier.tag_change _ _
    unfold forward;dsimp only;rw [z,Nat.add_sub_cancel,d,if_pos ⟨h,rfl⟩]
    intro w
    obtain ⟨b,m,t⟩ := Option.bind_eq_some_iff.mp w
    have n := congrArg unplace (show place (K+1) b = place (K+1) q.2 from Option.some.inj t)
    rw [Level.recover,Level.recover] at n;rw [m,n]
  exact fun m => (fwd _).mpr ⟨K,q,rfl,h,m⟩

theorem equivB (r : Reader) (a : Window (K+1) t.val.val) (l : t.val.val < ceiling K) (e : rho t = R x) :
    (lift r).toWeak x.val.val = some t.val.val ↔
    r.readB K (unplace x.val.val) = some (Tier.changeY K t.val.val) := by
  rw [← (lift r).inverse,← r.inverse,equiv r a l e]

def nested : Reader where
  readY k w := if tag w = k then R5Translator.nested.toOrdinary w else none
  readB k f := do
    let w ← R5Translator.nested.toWeak f
    if tag w = k then some w else none
  inverse := by
    intro k w f
    constructor
    · split
      · next a =>
        intro h;rw [(R5Translator.nested.inverse _ _).mp h];simp [a]
      simp
    intro h
    obtain ⟨u,e,d⟩ := Option.bind_eq_some_iff.mp h
    split at d
    · next a =>
      obtain rfl := Option.some.inj d;rw [if_pos a];exact (R5Translator.nested.inverse _ _).mpr e
    contradiction
  sound := by
    intro k w f h
    split at h
    · next a =>
      obtain ⟨i,b⟩ := (Figure.Nest.graph _ _).mp h
      obtain rfl : i = k := b.matched.tier.symm.trans a
      obtain ⟨s,x,u,v⟩ := b.matched
      refine ⟨s,x,u,?_⟩
      have m : Slice i (board s) := ⟨⟨_,rfl⟩,v.base,v.attached⟩
      rw [← core,m.rank,v.fixed.eq]
    contradiction

end R5Global.Layers
