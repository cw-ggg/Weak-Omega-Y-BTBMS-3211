import R5ZCantorLiftFrontierGuard
/-! Checking descent at the two read ports gives termination on all finite
heads. The check is inert exactly when the original calls descend. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5Z.Cantor.Queries.LiftRun.Frontier.Decide
open R5ZTipDepth (Port forward backward Solved)
open R5ZHeadWF (yFace bFace)
open Weak (Word)
open BTBMS (Forest)
variable (p : Port Word) (q : Port Forest)

def safeY := { p with read := (guarded yRun weakTest (forward p q)).read }
def safeB := { q with read := (guarded bRun ordinaryTest (backward q p)).read }

abbrev toB := forward (safeY p q) (safeB p q)
abbrev toY := backward (safeB p q) (safeY p q)

theorem starts : Starts (toB p q) (toY p q) :=
  ⟨guarded_initial yRun weakTest (forward p q) Codec.words_ok,
    guarded_initial bRun ordinaryTest (backward q p) Codec.forests_ok⟩

theorem terminates : Solved yRun bRun (toB p q) yFace.Fin ∧ Solved bRun yRun (toY p q) bFace.Fin :=
  ⟨R5ZTipDescent.solvedY (starts p q).1,R5ZTipDescent.solvedB (starts p q).2⟩

theorem unchanged (u : Starts (forward p q) (backward q p)) :
    toB p q = forward p q ∧ toY p q = backward q p :=
  ⟨guarded_eq yRun weakTest (forward p q) Codec.words_ok u.1,
    guarded_eq bRun ordinaryTest (backward q p) Codec.forests_ok u.2⟩

theorem safe_iff : Tests (toB p q) (toY p q) ↔ Starts (forward p q) (backward q p) ∧ Execution.Correct p q := by
  constructor
  · intro t
    obtain ⟨a,b⟩ := finite_heads _ _ t
    have u : Starts (forward p q) (backward q p) := by
      constructor
      · apply guarded_needed yRun weakTest (forward p q) Codec.words_ok bRun
        intro x v
        obtain ⟨n,y,e,_⟩ := a x v.fin
        exact ⟨n,y,e⟩
      apply guarded_needed bRun ordinaryTest (backward q p) Codec.forests_ok yRun
      intro y v
      obtain ⟨n,x,e,_⟩ := b y v.fin
      exact ⟨n,x,e⟩
    rw [(unchanged p q u).1,(unchanged p q u).2] at t
    exact ⟨u,t⟩
  rintro ⟨u,t⟩
  rw [(unchanged p q u).1,(unchanged p q u).2];exact t

theorem safe_scan : ¬ (Starts (forward p q) (backward q p) ∧ Execution.Correct p q) ↔
    ∃ k, ∀ m ≥ k, ∃ t, scan (toB p q) (toY p q) m = some t := by
  rw [←safe_iff,scan_iff _ _ (starts p q).reached]
end R5Z.Cantor.Queries.LiftRun.Frontier.Decide
