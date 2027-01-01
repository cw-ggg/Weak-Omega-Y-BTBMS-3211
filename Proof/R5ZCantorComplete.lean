import R5ZCantorReference
import R5ZStrongRun
/-! Executable outer arithmetic on all weak standard inputs.
The direct strong loop is used with the independent reference for the crowns. -/
set_option autoImplicit false
namespace R5Z.Cantor.Weak
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr)
open OmegaY.Normalization (rank)
open OmegaY.PTO (rho)
open Roots (raw)
open Ordinal hiding zero
open scoped Ordinal

theorem strong_ok : StrongMap StrongRun.strong := by
  intro s e
  exact ⟨_,rfl,StrongRun.output_spec e⟩

def assemble := expand StrongRun.strong canonical

theorem assemble_rank (a : Pack) (h : Normal Y.score a.term) :
    ∃ x : GeneratedExpr, assemble a = raw x ∧ rho x = val Y.score a.term := output strong_ok crown_ok a h

theorem assemble_decompose (x : GeneratedExpr) : assemble (decompose (raw x)) = raw x :=
  expand_cnf prefix_ok strong_ok crown_ok x

theorem decompose_assemble (a : Pack) (h : Normal Y.score a.term) :
    (decompose (assemble a)).term = a.term := cnf_expand prefix_ok strong_ok crown_ok a h

theorem log_readback {t : Expr} (h : Thin.Shape t) (q : Letter.Relative t) :
    thin StrongRun.strong (thinLog canonical t.val) = t.val := thin_log prefix_ok strong_ok h q

theorem log_writeback (a : Pack) (h : Normal Y.score a.term) :
    (thinLog canonical (thin StrongRun.strong a)).term = a.term := log_thin prefix_ok strong_ok h

def add (v w : Word) := assemble (plus Ylt (decompose v) (decompose w))

theorem add_rank (x y : GeneratedExpr) : ∃ z : GeneratedExpr, add (raw x) (raw y) = raw z ∧
    rho z = rho x + rho y := by
  obtain ⟨h,k⟩ := plus_spec ylt (decompose_rank x).1 (decompose_rank y).1
  obtain ⟨z,v,w⟩ := assemble_rank _ h
  rw [k,(decompose_rank x).2,(decompose_rank y).2] at w
  exact ⟨z,v,w⟩

end R5Z.Cantor.Weak
