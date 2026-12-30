import R5ELimitMark
/-! 本层消去与相邻层消去共用一个严格下降量。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global.Layers.ELimit.Global
open Eps
open Beyond
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index Roof pack Occupied)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window low Can)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY massY massB)
open R5Series.Figure.Gate.Zero (Clean add)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank chambers)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K j r n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
open Higher (Free Removed raised smaller small)
theorem eliminate (a : Short K p) (d : Higher.Free K p) (g : Translation)
    (ih : ∀ q, Short K q → massY (send K q).1 < massY (send K p).1 → Range g (send K q)) :
    Range g (send K p) := by
  rcases d with d|d
  · rcases Figure.Gate.Zero.reduced a d with u|⟨j,r,v,q,w,b,l,rfl,i,x⟩|⟨v,q,b,c,z,rfl,i,k,x,y⟩
    · exact .form (.good u)
    · exact .plug w b l (ih _ b (Higher.smaller b a i x).1)
    exact .plus b c z (ih _ b (Higher.smaller b a i x).1) (ih _ c (Higher.smaller c a k y).1)
  exact .form d

theorem resolve (g : Translation) (d : Removed w) (ih : ∀ t : GeneratedExpr,
    massY t.val.val < massY w → Atom t.val.val → ∃ x, Range g (t.val.val,x)) : ∃ x, Range g (w,x) := by
  obtain ⟨k,p,b,rfl,h⟩ := d
  refine ⟨_,eliminate b h g ?_⟩
  intro q a l
  obtain ⟨e,u,_⟩ := Higher.raised a
  obtain ⟨t,x,j,_,_⟩ := e
  rw [← j] at l u
  obtain ⟨y,r⟩ := ih t l u.1
  rw [j] at r
  have eq : y = (send k q).2 := ((rank g r).identify (Higher.raised a).1).mp rfl
  subst y;exact r


def Left (w : List ℕ) := Eps.Global.Left w ∧ (Can w → ¬ Mark w)

def Right (f : Forest) := Eps.Global.Right f ∧ (Visible f → ¬ MarkB (tierB f) (unplace f))

instance (w : List ℕ) : Decidable (Left w) := by unfold Left;infer_instance
instance (f : Forest) : Decidable (Right f) := by unfold Right Visible;infer_instance

theorem agree (e : rho s = R x) : Left s.val.val ↔ Right x.val.val := by
  rw [Left,Right,← Eps.Global.agree e,← visible e]
  apply and_congr_right;intro h
  apply forall_congr';intro a
  obtain ⟨d,b⟩ := extract (p:=raw s x) ⟨s,x,rfl,rfl,e⟩ (checked_rest ((Higher.left _).mpr h.1) a)
  have r : tierB x.val.val = tag s.val.val := (congrArg tierB (congrArg Prod.snd b)).trans (lift_up d).2.2.2
  rw [r];apply not_congr
  obtain ⟨t,y,z,_⟩ := Figure.Gate.Zero.real d.1
  change Mark (strip (raw s x)).1 ↔ MarkB (tag s.val.val) (strip (raw s x)).2
  rw [z] at d ⊢;exact mark_iff d

def Solves (g : Translation) := ∀ s : GeneratedExpr, Left s.val.val → ∃ x, g.toOrdinary s.val.val = some x

theorem local_step_below {o : Ordinal.{0}} (g : Translation) (a : Inner K p) (l : ¬ (LastY p.1 ∧ ¬ Mark p.1))
    (bnd : Higher.Lower K o p)
    (ih : ∀ q, Inner K q → Higher.Lower K o q → massY (Beyond.up K q).1 < massY (Beyond.up K p).1 → Range g (Beyond.up K q)) :
    Range g (Beyond.up K p) := by
  by_cases u : Mark p.1
  · obtain ⟨s,x,rfl,_,l0⟩ := bnd
    obtain ⟨t,y,b,d,v,e,k⟩ := marked a u
    rw [e] at ih ⊢
    exact .peak b d v (ih _ b ⟨_,_,rfl,b.1,(Eps.gt _).trans (k.symm.trans_lt l0)⟩ (ELimit.size b d v).1)
  have l : ¬ LastY p.1 := fun h => l ⟨h,u⟩
  by_cases c : Clean p.1
  · obtain ⟨s,x,rfl,_,l0⟩ := bnd
    by_cases d : Deep s.val.val
    · obtain ⟨t,y,b,f,e,z⟩ := last_four a d (of_not_not (not_and.mp l d))
      rw [e] at a ih ⊢
      exact .rise b f a.2 (ih _ b ⟨_,_,rfl,b.1,(OneY.PairPTO.epsilonAbove_lt _).trans (z.symm.trans_lt l0)⟩ (rise_size b f a.2).1)
    obtain ⟨t,y,b,h,u,v⟩ := gapY a c d
    have z := cert b h
    obtain ⟨_,_,k⟩ := door z
    have j := (a.1.1.lt z.top).mp v
    rw [k.eq] at j
    obtain ⟨q,w,m,e⟩ := Eps.inside a c z u (((Figure.Nest.rank_lt _ _).mpr j).trans_eq k.rank)
    obtain ⟨o,r,_⟩ := Eps.smaller b w h m
    obtain ⟨v0,x0,rfl,v1⟩ := Figure.Gate.Zero.real w.1
    have m0 := m;rw [k.eq] at m0
    obtain ⟨_,_,g,_,r0,_⟩ := k.local_rank v1.1 ((Figure.Nest.rank_lt _ _).mpr m0)
    obtain ⟨rfl,rfl⟩ := Figure.Nest.raw_inj (e.trans g)
    have k0 := ((Ordinal.right_le_opow (R x0) one_lt_omega0).trans
      (Ordinal.le_mul_right _ b.1.1.info.1)).trans_lt (r0.symm.trans_lt l0)
    rw [e] at ih ⊢
    exact .join b w ⟨h,(Eps.bound b w h).mpr m⟩ (ih _ b ⟨_,_,rfl,b.1,u.trans l0⟩ o) (ih _ w ⟨_,_,rfl,v1,k0⟩ r)
  obtain ⟨q,t,d,v,f,rfl⟩ := (Figure.Gate.Zero.factor a.1).mp c
  obtain ⟨u,w⟩ := inner_parts d v f a
  obtain ⟨i,j,_⟩ := plus_size u w f
  obtain ⟨k,h⟩ := Higher.lower_add d v f bnd
  exact .sum u w f (ih _ u k i) (ih _ w h j)

theorem local_step (g : Translation) (a : Inner K p) (l : ¬ (LastY p.1 ∧ ¬ Mark p.1))
    (ih : ∀ q, Inner K q → massY (Beyond.up K q).1 < massY (Beyond.up K p).1 → Range g (Beyond.up K q)) :
    Range g (Beyond.up K p) := by
  obtain ⟨_,_,rfl,b⟩ := Figure.Gate.Zero.real a.1
  exact local_step_below g a l ⟨_,_,rfl,b,(inner b).mp a⟩ (fun q r _ => ih q r)

theorem local_resolve (g : Translation) (b : Higher.Rest s.val.val) (l : ¬ (Can s.val.val → LastY s.val.val ∧ ¬ Mark s.val.val))
    (ih : ∀ t : GeneratedExpr, massY t.val.val < massY s.val.val → Atom t.val.val → ∃ x, Range g (t.val.val,x)) :
    ∃ x, Range g (s.val.val,x) := by
  obtain ⟨u,k⟩ := Classical.not_imp.mp l
  have a := (extract (p:=raw s (R5WEquality.iso s)) ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso s).symm⟩
    (checked_rest b u)).1
  refine ⟨_,local_step g a k ?_⟩
  intro q c m
  obtain ⟨e,v,_⟩ := lift_up c
  obtain ⟨t,y,f,_,_⟩ := e
  change Check (tag s.val.val) (Beyond.up (tag (raw s (R5WEquality.iso s)).1) q).1 at v
  rw [← f] at m v
  obtain ⟨x,d⟩ := ih t m v.1.1
  rw [f] at d
  have eq : x = (Beyond.up (tag s.val.val) q).2 := ((rank g d).identify (lift_up c).1).mp rfl
  subst x;exact d

end R5Global.Layers.ELimit.Global
