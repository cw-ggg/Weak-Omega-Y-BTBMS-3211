import R5HighCover
import R5HighReadback

/-! 同一首池与正在审计的实选票据。行的来源只要求逐张票据保留首切选中位。 -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000
namespace R5HighBlocks
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WHistory R5KProgram R5WFreeze R5WArrivals
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {n : ℕ} {D : Decoder n} {Q : Extra n} {A₀ : Raw (Tests V)}

structure Request (H : HeadData V) (R : RawModel (Tests V))
    (D : Decoder n) (Q : Extra n) (A₀ : Raw (Tests V)) where
  d : Num V → Num V
  t : Num V → Num V
  root : R5HighRoot.Request R H D d A₀
  base : R5HighFuse.Base H
  E : BitTest (good n)
  cert : Certified D E
  history : Book R H D (R5WJoin.checks D Q) d t
  b : R5WKeys.Checked R D
  sound : R5WPrices.Sound R D
  A : Type
  B : Type
  C : Type
  K : Type
  [oA : LinearOrder A]
  [oB : LinearOrder B]
  [oC : LinearOrder C]
  [oK : LinearOrder K]
  ord : R5WKeys.TextOrder R H A
  P : R5WKeys.Parts H A B
  k : Keys V (WithBot K)
  scale : R5WRender.Scale R ord K
  value : ∀ x i, k.value x i = ↑(scale.value (x,.cut i))
  trim : R5WPrices.Trim ord (R5WPrices.pureZero sound root.names) C
  top : R5WKeys.Complete R ord P
  read : R5WKeys.Reads R P k
  letters : R5WPrices.Letters P trim.alpha
  rows : R5WChart.Rows H
  audit : R5WPrices.Audit R D P trim.alpha rows
  active : R5WGoodPart.ActiveTest rows
  picked : ∀ z : rows.Occ, (root.slice k).selected z.val.1
  within : ∀ z : rows.Occ, z.val.2 < R5WKeys.lengthAt R H z.val.1
  logged : ∀ z : rows.Occ, ∀ i < R5WKeys.lengthAt R H z.val.1,
    R5WPrices.Logged R H z.val.1 (R5WPrices.val R (R5WPrices.col R H z.val.1) i)
  priority : Test H (BoundedDef.up {BoundedDef.old} BoundedDef.old)
    (fun v => root.inputs.p.rank v.1 ≤ root.inputs.p.rank v.2)

attribute [instance] Request.oA Request.oB Request.oC Request.oK
namespace Request
variable (X : Request H R D Q A₀)
abbrev pick := (X.root.slice X.k).selected
abbrev closed := R5WBlocks.pool R X.d H X.root.key X.root.r
abbrev first := X.root.raw X.k

def Decomposition (i : Fin (n+1)) :=
  ∃ B : R5WGoodPart.Blocks H X.first X.closed (R5WGoodPart.Used X.audit i) X.letters.code,
    R5WGoodPart.Payments B (Set.range X.root.u) X.pick
end Request
end

open BoundedDef (up)
open Bare.Endpoint.Local
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {Γ : Set (X → U)}
  (B : R5HighFuse.Base H) (t : Gather V Γ)
include B t
theorem allObj {p : X → Old V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)}, Gather V Δ → ∀ π : Y → X, Ren Δ Γ π →
      ∀ y : Y → Old V, Var Δ (old ∘ y) → Test H Δ (fun z => p (π z) (y z))) :
    Test H Γ (fun z => ∀ y, p z y) :=
  (h (R5HighCover.extend B t (objects _)) Prod.fst (fun f m => .inr ⟨⟨f,m⟩,rfl⟩) Prod.snd
    (Var.snd _ _)).all t (objects _)

theorem exObj {p : X → Old V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)}, Gather V Δ → ∀ π : Y → X, Ren Δ Γ π →
      ∀ y : Y → Old V, Var Δ (old ∘ y) → Test H Δ (fun z => p (π z) (y z))) :
    Test H Γ (fun z => ∃ y, p z y) :=
  (h (R5HighCover.extend B t (objects _)) Prod.fst (fun f m => .inr ⟨⟨f,m⟩,rfl⟩) Prod.snd
    (Var.snd _ _)).ex t (objects _)

theorem exNum {p : X → Num V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)}, Gather V Δ → ∀ π : Y → X, Ren Δ Γ π →
      ∀ y : Y → Num V, Var Δ (nat ∘ y) → Test H Δ (fun z => p (π z) (y z))) :
    Test H Γ (fun z => ∃ y, p z y) :=
  (h (R5HighCover.extend B t (nums _)) Prod.fst (fun f m => .inr ⟨⟨f,m⟩,rfl⟩) Prod.snd
    (Var.snd _ _)).ex t (nums _)

end R5HighBlocks
