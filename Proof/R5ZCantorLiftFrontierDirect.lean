import R5ZCantorLiftFrontierOutcome
import R5ZTermGeneral
/-! Total tests on pairs of raw heads. Each response uses the first budget
which covers its own finite call tree. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Port forward backward)
open R5ZTermGeneral (resolveY resolveB resolveY_eq resolveB_eq)
open R5ZHeadWF (yFace bFace)
open R5ZTipOrder (Same)
open Weak (Word)
open BTBMS (Forest)
variable {X Z : Type} {F : Face X} {G : Face Z} {N : Names X} {T : Names Z}

def reply [DecidableEq X] [DecidableEq Z] (A : LiftRun X) (f : Recognizer F) (g : Recognizer G)
    (u : X → Option Z) (x : X) : Bool := !(live A f x) || (u x).any (pays F g x)

theorem reply_iff [DecidableEq X] [DecidableEq Z] (A : LiftRun X) (f : Recognizer F) (g : Recognizer G)
    (c : F.c.Correct N) (u : X → Option Z) : (∀ x, reply A f g u x = true) ↔ Answers A F G u := by
  apply forall_congr';intro x
  rw [←live_iff A f c]
  cases a : live A f x <;> cases b : u x <;> simp [reply,a,b,pays_iff]

def compatible [LinearOrder X] [LinearOrder Z] (A : LiftRun X) (D : LiftRun Z)
    (f : Recognizer F) (g : Recognizer G) (u : X → Option Z) (v : Z → Option X) (x : X) (y : Z) :=
  !(live A f x && live D g y && mismatch x y (some (u x)) (some (v y)))

theorem compatible_iff [LinearOrder X] [LinearOrder Z] (A : LiftRun X) (D : LiftRun Z)
    (f : Recognizer F) (g : Recognizer G) (c : F.c.Correct N) (d : G.c.Correct T)
    (u : X → Option Z) (v : Z → Option X) :
    (∀ x y, compatible A D f g u v x y = true) ↔ Matches A D F G u v := by
  have neg (b : Bool) : (!b) = true ↔ ¬ (b = true) := by cases b <;> decide
  simp only [compatible,neg,Bool.and_eq_true,live_iff A f c,
    live_iff D g d,mismatch_iff,Option.some.injEq]
  constructor
  · intro h x a y b l k i j
    by_contra r
    exact h x y ⟨⟨a,b⟩,k,l,i,j,r⟩
  rintro h x y ⟨⟨a,b⟩,k,l,i,j,r⟩
  exact r (h x a y b l k i j)

namespace Decide
variable (p : Port Word) (q : Port Forest)

def weakAnswer := resolveY (safeY p q) (safeB p q) (starts p q).1
def ordinaryAnswer := resolveB (safeY p q) (safeB p q) (starts p q).2

theorem weak_agrees : Agrees yRun bRun yFace (toB p q) (weakAnswer p q) :=
  fun _ h => resolveY_eq (starts p q).1 h.fin

theorem ordinary_agrees : Agrees bRun yRun bFace (toY p q) (ordinaryAnswer p q) :=
  fun _ h => resolveB_eq (starts p q).2 h.fin

def pair (x : Word) (y : Forest) : Bool :=
  reply yRun weakTest ordinaryTest (weakAnswer p q) x &&
    reply bRun ordinaryTest weakTest (ordinaryAnswer p q) y &&
    compatible yRun bRun weakTest ordinaryTest (weakAnswer p q) (ordinaryAnswer p q) x y

theorem pairs : (∀ x y, pair p q x y = true) ↔ Starts (forward p q) (backward q p) ∧
    Execution.Correct p q := by
  rw [←safe_iff,outcome (weak_agrees p q) (ordinary_agrees p q),
    ←reply_iff yRun weakTest ordinaryTest Codec.words_ok,
    ←reply_iff bRun ordinaryTest weakTest Codec.forests_ok,
    ←compatible_iff yRun bRun weakTest ordinaryTest Codec.words_ok Codec.forests_ok]
  simp only [pair,Bool.and_eq_true]
  exact ⟨fun h => ⟨fun x => (h x .empty).1.1,fun y => (h [] y).1.2,fun x y => (h x y).2⟩,
    fun ⟨f,g,t⟩ x y => ⟨⟨f x,g y⟩,t x y⟩⟩
end Decide
end R5Z.Cantor.Queries.LiftRun.Frontier
