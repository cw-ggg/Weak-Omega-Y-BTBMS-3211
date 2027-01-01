import R5ZCantorHeadLaw
import R5ZCantorSiteNative
import R5ZReletterBT
import R5ZReletterY
import R5ZHeadWF
import R5ZHeadNatural
/-! From the finite-index head operations to the two converters on native inputs.
    Only the outer real-head step performs dense renumbering. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Cantor.Queries.Heads
open R5ZHeadWF (bFace yFace)
open Weak (Word)
open BTBMS (Forest)
open R5Translator (EqualRank Translation)
open Site (transportY transportB)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)

theorem weak_model : yFace.Model Y := ⟨Codec.word_ready,R5ZReletterY.law⟩
theorem ordinary_model : bFace.Model B := ⟨Codec.forest_ready,R5ZReletterBT.law⟩

abbrev Forward := Word → Option Forest
abbrev Backward := Forest → Option Word

def letterY (g : Forward) : WeakMap := transportY (yFace.alphabet bFace g)
def letterB (j : Backward) : OrdinaryMap := transportB (bFace.alphabet yFace j)

def fromY (g : Forward) := checkY (letterY g)
def fromBT (g : Forward) (j : Backward) := checkBT (letterY g) (letterB j)

structure Laws (g : Forward) (j : Backward) : Prop where
  weak : yFace.Core bFace g
  ordinary : bFace.Core yFace j
  back : yFace.Undo g j

namespace Laws
variable {g : Forward} {j : Backward} (p : Laws g j)
include p

theorem natural : yFace.Natural bFace g ∧ bFace.Natural yFace j ∧ bFace.Undo j g :=
  R5ZHeadNatural.main weak_model ordinary_model p.weak p.ordinary p.back R5ZHeadWF.wellY R5ZHeadWF.wellB

theorem heads : Site.Heads (yFace.alphabet bFace g) (bFace.alphabet yFace j) :=
  Face.pair weak_model ordinary_model p.weak p.natural.1 p.ordinary p.natural.2.1 p.back

theorem letters : Letters (letterY g) (letterB j) := Site.Heads.letters p.heads

theorem graphY (x : Word) (y : Forest) : fromY g x = some y ↔ EqualRank x y :=
  p.letters.graphY _ _

theorem graphBT (y : Forest) (x : Word) : fromBT g j y = some x ↔ EqualRank x y :=
  p.letters.graphBT _ _

theorem acceptsY (x : Word) : (∃ y, fromY g x = some y) ↔ ∃ s : GeneratedExpr, s.val.val = x :=
  p.letters.acceptsY _

theorem acceptsBT (y : Forest) : (∃ x, fromBT g j y = some x) ↔ ∃ t : Cut, t.val.val = y :=
  p.letters.acceptsBT _

theorem ordered {x u : Word} {y v : Forest}
    (e : fromY g x = some y) (l : fromY g u = some v) : x < u ↔ y < v := p.letters.ordered e l

theorem inverse (x : Word) (y : Forest) : fromY g x = some y ↔ fromBT g j y = some x :=
  (p.graphY x y).trans (p.graphBT y x).symm

def executable (p : Laws g j) : Translation := p.letters.executable
end Laws
end R5Z.Cantor.Queries.Heads
