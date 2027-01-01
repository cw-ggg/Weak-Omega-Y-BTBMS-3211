import R5ZTermGeneralCore
import R5ZCantorLiftFrontierDecide

namespace R5ZTermGeneral
open R5Z.Cantor R5Z.Cantor.Queries R5ZHeadWF
open LiftRun (yRun bRun)
open LiftRun.Frontier (Recognizer tagged tagged_iff)
open LiftRun.Frontier.Decide (weakTest ordinaryTest)
open R5ZTipDepth (Machine Port forward backward enough run eval limit)
open R5ZTipDescent (Initial solvedY solvedB)
open Weak (Word)
open BTBMS (Forest)

section
variable {X : Type} [DecidableEq X] {F : Face X} {N : Names X}

/-- 许可检查包括实际支持中的所有标签，不要求输入稳定。 -/
def permitted (t : Recognizer F) (x : X) : Bool :=
  t.real x && (F.q.support x).all (tagged F.c)

theorem permitted_iff (t : Recognizer F) (c : F.c.Correct N) (x : X) :
    permitted t x = true ↔ F.Fin x := by
  simp only [permitted,Bool.and_eq_true,List.all_eq_true,tagged_iff c,t.spec,Face.Fin,Tagged]

abbrev decideFin (t : Recognizer F) (c : ∀ x, permitted t x = true ↔ F.Fin x) : DecidablePred F.Fin :=
  fun x => decidable_of_iff (permitted t x = true) (c x)
end

abbrev finY : DecidablePred yFace.Fin := decideFin weakTest (permitted_iff weakTest Codec.words_ok)
abbrev finB : DecidablePred bFace.Fin := decideFin ordinaryTest (permitted_iff ordinaryTest Codec.forests_ok)

variable (p : Port Word) (q : Port Forest)
  (i : Initial yRun yFace (forward p q)) (j : Initial bRun bFace (backward q p))

def depthY := depth finY (ofSolved (solvedY i))
def depthB := depth finB (ofSolved (solvedB j))
def resolveY : Heads.Forward := resolve finY (ofSolved (solvedY i)) bRun
def resolveB : Heads.Backward := resolve finB (ofSolved (solvedB j)) yRun

variable {p q} {x : Word} {y : Forest} {n m : ℕ}

theorem resolveY_eq (v : yFace.Fin x) : resolveY p q i x = limit yRun bRun (forward p q) x :=
  resolve_eq finY (ofSolved (solvedY i)) v

theorem resolveB_eq (v : bFace.Fin y) : resolveB p q j y = limit bRun yRun (backward q p) y :=
  resolve_eq finB (ofSolved (solvedB j)) v

theorem depthY_isSome : (depthY p q i x).isSome = true ↔ yFace.Fin x :=
  depth_isSome finY (ofSolved (solvedY i))

theorem depthB_isSome : (depthB p q j y).isSome = true ↔ bFace.Fin y :=
  depth_isSome finB (ofSolved (solvedB j))

theorem depthY_iff : depthY p q i x = some n ↔ yFace.Fin x ∧
    enough yRun (forward p q) n x = true ∧ ∀ k < n, enough yRun (forward p q) k x = false :=
  depth_iff finY (ofSolved (solvedY i))

theorem depthB_iff : depthB p q j y = some n ↔ bFace.Fin y ∧
    enough bRun (backward q p) n y = true ∧ ∀ k < n, enough bRun (backward q p) k y = false :=
  depth_iff finB (ofSolved (solvedB j))

theorem stableY (e : depthY p q i x = some n) (l : n ≤ m) :
    run yRun bRun (forward p q) m x = resolveY p q i x ∧
    eval yRun bRun (forward p q) m x = some (resolveY p q i x) :=
  stable finY (ofSolved (solvedY i)) e l

theorem stableB (e : depthB p q j y = some n) (l : n ≤ m) :
    run bRun yRun (backward q p) m y = resolveB p q j y ∧
    eval bRun yRun (backward q p) m y = some (resolveB p q j y) :=
  stable finB (ofSolved (solvedB j)) e l

theorem resolveY_some : resolveY p q i x = some y ↔
    yFace.Fin x ∧ ∃ k, run yRun bRun (forward p q) k x = some y :=
  resolve_some finY (ofSolved (solvedY i))

theorem resolveB_some : resolveB p q j y = some x ↔
    bFace.Fin y ∧ ∃ k, run bRun yRun (backward q p) k y = some x :=
  resolve_some finB (ofSolved (solvedB j))

theorem resolveY_none : resolveY p q i x = none ↔
    ¬ yFace.Fin x ∨ ∀ k, run yRun bRun (forward p q) k x = none :=
  resolve_none finY (ofSolved (solvedY i))

theorem resolveB_none : resolveB p q j y = none ↔
    ¬ bFace.Fin y ∨ ∀ k, run bRun yRun (backward q p) k y = none :=
  resolve_none finB (ofSolved (solvedB j))

end R5ZTermGeneral
