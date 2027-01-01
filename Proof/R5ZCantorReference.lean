import R5ZCantorWeakWrite
import R5ZLetterProject
import ScaleNormalization
import OmegaCut
/-! Independent executable instantiation. Phyrion1343's verified normalization algorithm
supplies a reference for the two local crown operations. -/
set_option autoImplicit false
namespace R5Z.Cantor.Weak
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr Generated)
open OmegaY.Normalization (rank generated_rank spec)
open OmegaY.PTO (rho)
open Roots (raw)
open Ordinal hiding zero
open scoped Ordinal

def canonical (w : Word) : Word :=
  letI := OmegaY.Normalization.Bridge.legal w
  if h : OmegaY.Canonical.Legal w then (OmegaY.Normalization.Scale.normalize ⟨w,h⟩).val else []

theorem canonical_eq (s : Expr) : canonical s.val = (OmegaY.Normalization.normal s).val := by
  unfold canonical
  rw [dif_pos s.property,OmegaY.Normalization.Scale.normalize_eq]

theorem prefix_ok : Primitive canonical := fun {_} _ _ => canonical_eq _
theorem crown_ok : CrownMap canonical := fun {_} _ _ => canonical_eq _

theorem projection {s : Expr} (u : Letter.Strong s) (k : Letter.Relative s) :
    ∃! t : Expr, Letter.Crown s t ∧ canonical s.val = t.val := by
  exact ⟨_,⟨Letter.crown_normal u k,canonical_eq _⟩,
    fun t h => h.1.unique (Letter.crown_normal u k)⟩

def decompose (w : Word) := cnf canonical w

theorem decompose_rank (x : GeneratedExpr) : Normal Y.score (decompose (raw x)).term ∧
    val Y.score (decompose (raw x)).term = rho x := read prefix_ok x

theorem canonical_standard (x : GeneratedExpr) : canonical (raw x) = raw x :=
  (canonical_eq x.val).trans (congrArg Subtype.val ((OmegaY.Normalization.fixed _).mpr x.property))

def valid (w : Word) : Bool :=
  letI := OmegaY.Normalization.Bridge.legal w
  decide (OmegaY.Canonical.Legal w) && decide (canonical w = w)

theorem valid_iff (w : Word) : valid w = true ↔ ∃ x : GeneratedExpr, raw x = w := by
  letI := OmegaY.Normalization.Bridge.legal w
  rw [valid,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨l,e⟩
    let s : Expr := ⟨w,l⟩
    exact ⟨⟨_,(spec s).1⟩,(canonical_eq s).symm.trans e⟩
  rintro ⟨x,rfl⟩;exact ⟨x.val.property,canonical_standard x⟩

end R5Z.Cantor.Weak
