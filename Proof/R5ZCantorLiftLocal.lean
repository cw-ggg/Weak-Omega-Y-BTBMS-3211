import R5ZCantorLiftJoint
import R5ZCantorLiftAcross
/-! Local promotion data used in both the direct and inverse recursions. -/
set_option autoImplicit false
namespace R5Z.Cantor.Queries.LiftRun
open Named (Books heads)
variable {α β : Type} [LinearOrder α] [LinearOrder β]

structure Side (A : LiftRun α) (F : Face α) (N : Names α) (S : α → Prop) : Prop where
  query : A.site.q = F.q
  codec : A.site.c = F.c
  model : F.Model N
  src : A.site.Source N S F.real
  sup : A.site.Support S
  graft : A.site.Graft N S F.real

structure Piece (A : LiftRun α) (F : Face α) (N : Names α) (S P : α → Prop)
    (b : Books α α) (w : List α) : Prop where
  cover : A.Cover N S F.real b w
  low : Tagged F.c b.old
  prior : ∀ h, A.Calls b w h → P h

structure Align (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (N : Names α) (M : Names β) (S : α → Prop) (T : β → Prop)
    (P : α → Prop) (Q : β → Prop) (f : α → Option β) : Prop where
  left : Side A F N S
  right : Side D G M T
  empty : A.site.Empty D.site
  fin : ∀ x, P x → F.Fin x
  target : ∀ y, Q y → G.Fin y
  inv : Invariant F N P
  seg : Segment F G P Q f
  nat : NaturalOn F N G M P f

def AcrossLT (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (N : Names α) (S : α → Prop)
    (P : α → Prop) (f : α → Option β) :=
  ∀ b w c v, Piece A F N S P b w → Piece A F N S P c v →
    ∀ e u a t, A.transfer D f b w = some (e,u) → A.transfer D f c v = some (a,t) →
    JointLT F b w c v → JointLT G e u a t
end R5Z.Cantor.Queries.LiftRun
