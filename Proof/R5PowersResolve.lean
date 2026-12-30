import R5PowersGap
/-! 本层消去与相邻层消去共用一个严格下降量。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global.Layers.Powers.Global
open Beyond
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index Roof pack Occupied)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window low Can)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY massY massB)
open R5Series.Figure.Gate.Zero (Clean Fits add)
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
  obtain ⟨e,u,_⟩ := raised a
  obtain ⟨t,x,j,_,_⟩ := e
  rw [← j] at l u
  obtain ⟨y,r⟩ := ih t l u.1
  rw [j] at r
  have eq : y = (send k q).2 := ((rank g r).identify (raised a).1).mp rfl
  subst y;exact r


def Solves (g : Translation) := ∀ s : GeneratedExpr, Left s.val.val → ∃ x, g.toOrdinary s.val.val = some x

theorem local_step (g : Translation) (a : Inner K p) (l : ¬ CoreY p.1)
    (ih : ∀ q, Inner K q → massY (Beyond.up K q).1 < massY (Beyond.up K p).1 → Range g (Beyond.up K q)) :
    Range g (Beyond.up K p) := by
  by_cases c : Clean p.1
  · obtain ⟨s,x,rfl,_⟩ := Figure.Gate.Zero.real a.1
    obtain ⟨q,d,k,e⟩ := last_three a c (of_not_not (not_and.mp l c))
    rw [e] at ih ⊢
    exact .mul d k (ih _ d (times_size d k).1)
  obtain ⟨q,t,d,v,f,rfl⟩ := (Figure.Gate.Zero.factor a.1).mp c
  obtain ⟨u,w⟩ := inner_parts d v f a
  obtain ⟨i,j,_⟩ := plus_size u w f
  exact .sum u w f (ih _ u i) (ih _ w j)

theorem local_resolve (g : Translation) (b : Higher.Rest s.val.val) (l : ¬ (Can s.val.val → CoreY s.val.val))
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

theorem project_resolve (g : Translation) (b : Beyond.Rest s.val.val)
    (l : ¬ (Can s.val.val → ∀ i, ¬ Span i (tag s.val.val) s.val.val))
    (ih : ∀ t : GeneratedExpr, massY t.val.val < massY s.val.val → Atom t.val.val → ∃ x, Range g (t.val.val,x)) :
    ∃ x, Range g (s.val.val,x) := by
  obtain ⟨u,k⟩ := Classical.not_imp.mp l
  obtain ⟨i,r⟩ := not_forall.mp k
  have a := (extract (p:=raw s (R5WEquality.iso s)) ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso s).symm⟩
    (checked_rest b.1 u)).1
  obtain ⟨q,c,z,h⟩ := inside (i:=i) a (b.2 u).1 (of_not_not r)
  have m := (Powers.smaller (cert i _) c z).1
  rw [← h] at m
  obtain ⟨e,v,_⟩ := lift_up c
  obtain ⟨t,y,f,_,_⟩ := e
  change Check (tag s.val.val) (Beyond.up (tag (raw s (R5WEquality.iso s)).1) q).1 at v
  rw [← f] at m v
  obtain ⟨x,d⟩ := ih t m v.1.1
  rw [f] at d
  have eq : x = (Beyond.up (tag s.val.val) q).2 := ((rank g d).identify (lift_up c).1).mp rfl
  subst x
  have y' := Range.project i c z d
  rw [← h] at y';exact ⟨_,y'⟩

end R5Global.Layers.Powers.Global
