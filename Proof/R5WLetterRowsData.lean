import R5WJoin
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5WLetterRows
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WHistory R5WFreeze R5WJoin R5WGoodPart R5WArrivals
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {Q : Extra n}
  {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) (i : Fin (n+1))

structure Data where
  row : X.C → Old V
  len : X.C → Num V
  kid : X.C → Num V → Old V
  tag : Old V → Label M.toHeadData
  low : BoundedDef.Def V (up {old} (HullTriangle.mark (H := M.toHeadData))) (fun z => tag z.1 = ↑z.2)
  read : R5WArrivals.Test M.toHeadData (up {old} old)
    (fun z => ∃ c, Used X.audit i c ∧ X.letters.code c = z.1 ∧ row c = z.2)
  dom : ∀ c, Used X.audit i c → Graph.OnDomain (part V) (row c) (OldInduction.old M.toHeadData (len c))
  atKid : ∀ c, Used X.audit i c → ∀ j, smallLt M.toHeadData j (len c) → R5WDescent.At M.toHeadData (row c) j (kid c j)
  tag_eq : tag = (X.pre.raw X.pre.first).name

variable {X i}
abbrev Data.key (B : Data X i) := R5WRead.letter (X.pre.raw X.pre.first)
    (R5WBlocks.pool R X.d M.toHeadData X.key X.r) B.tag (fun _ => false)
end
end R5WLetterRows
