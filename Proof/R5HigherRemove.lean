import R5HigherEdge

/-! 全域互译只需在尚未读出的原子余类上补充外部配对。 -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global.Layers.Higher
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index Roof pack Occupied)
open R5Series.Figure.Gate.Zero (Side Form CoreY CoreB)
open R5Series.Figure.Gate.Zero.Side (weak ordinary)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window low Can)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY stop)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank chambers)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K j r n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
open Exponents.Tier (massY massB)

def Free (K : ℕ) (p : Data) := ¬ CoreY K p.1 ∨ Form K p

def Removed (w : List ℕ) := ∃ K p, Short K p ∧ w = (send K p).1 ∧ Free K p

def Rest (w : List ℕ) := Layers.Rest w ∧ ¬ Removed w

def Solves (g : Translation) := ∀ s : GeneratedExpr, Rest s.val.val → ∃ x, g.toOrdinary s.val.val = some x

theorem form_free (a : Form K p) : Removed (send K p).1 := ⟨K,p,a.short,rfl,.inr a⟩

theorem plus_free (a : Short K p) (b : Short K q) (c : Figure.Gate.Zero.Fits p q) :
    Removed (send K (Figure.Gate.Zero.add p q)).1 :=
  ⟨K,_,Figure.Gate.Zero.sum a b c,rfl,.inl fun d => Figure.Gate.Zero.sum_not_clean a b d.1⟩

theorem pack_free (a : Roof K j r p) (b : Short K q) (c : q.2 < p.2) :
    Removed (send K (pack j r p q)).1 := ⟨K,_,small a b c,rfl,.inl (blocked a b c)⟩

theorem eliminate (a : Short K p) (d : Free K p) (g : Translation)
    (ih : ∀ q, Short K q → massY (send K q).1 < massY (send K p).1 → Range g (send K q)) :
    Range g (send K p) := by
  rcases d with d|d
  · rcases Figure.Gate.Zero.reduced a d with u|⟨j,r,v,q,w,b,l,rfl,i,x⟩|⟨v,q,b,c,z,rfl,i,k,x,y⟩
    · exact .form (.good u)
    · exact .plug w b l (ih _ b (smaller b a i x).1)
    exact .plus b c z (ih _ b (smaller b a i x).1) (ih _ c (smaller c a k y).1)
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

end R5Global.Layers.Higher
