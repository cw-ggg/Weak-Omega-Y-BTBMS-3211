import R4ForestRank
import KPLevels.KLower

/-! The same external declared program in the marked model and at the K endpoint. -/
set_option autoImplicit false
namespace R4Forest
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA

/-- This is a test on all marked models, including nonstandard ones. -/
def Tested (Q : Declared.Order) : Prop :=
  ∀ {U : Type} [Nonempty U] (V : Nat → U → U → Prop), Schema.Models V Schema.Marked →
    ∃ H : HeadData V, Bare.Holds H Q

theorem tested_iff (Q : Declared.Order) : Tested Q ↔ Bare.proves Schema.KNamed Q := by
  rw [Schema.same_wo, Bare.proof_iff (fun _ e => Schema.marked_first e)]
  constructor
  · intro test U _ V model
    obtain ⟨H, holds⟩ := test V model
    exact (Bare.valid_wo H Q).mpr holds
  · intro pr U _ V model
    obtain ⟨B, eq⟩ := Schema.head_of_named (Schema.marked_named model)
    have valid := pr V model
    rw [eq] at valid ⊢
    exact ⟨B.lifted, (Bare.valid_wo B.lifted Q).mp valid⟩

/-- The comparison is against the original unpadded domain. An order embedding
suffices even if the recursive presentation uses additional codes. -/
abbrev Codes (n : Nat) (Q : Declared.Order) :=
  RelEmbedding (α := Closed n) (β := {x // Descent.inside standard Q.dom x})
    (· < ·) (fun x y => standard Q.rel x.val y.val)

/-- The quantifier on `n` is external. No sequence of chosen programs is required. -/
def Programs : Prop := ∀ n, ∃ Q : Declared.Order, Nonempty (Codes n Q) ∧ Tested Q

theorem Programs.closedWO (programs : Programs) (n : Nat) : IsWellOrder (Closed n) (· < ·) := by
  obtain ⟨Q, ⟨emb⟩, _⟩ := programs n
  exact { wf := emb.wellFounded Q.wo.wf
          trichotomous := fun _ _ h₁ h₂ => le_antisymm (not_lt.mp h₂) (not_lt.mp h₁) }

theorem Programs.lower_K (programs : Programs) :
    strictRank (belowWO programs.closedWO) ≤ Bare.pto Schema.KNamed := by
  apply lower
  intro n
  obtain ⟨Q, ⟨emb⟩, test⟩ := programs n
  let _ := programs.closedWO n
  let _ := Q.wo
  exact le_trans emb.ordinal_type_le (Bare.otp_le ((tested_iff Q).mp test))

#print axioms tested_iff
#print axioms Programs.closedWO
#print axioms Programs.lower_K

namespace Histories
open BTBMS BTBMS.Scan

/-- A history consists of a seed index and a finite list of actual steps.
`paperOp` rejects further steps after the empty forest. -/
def value (i : Nat) : Option Forest := do
  let (m, ns) ← (Encodable.decode i : Option (Nat × List Nat))
  ns.foldlM paperOp (seed m)

theorem represented (E : Forest) : IsStd E ↔ ∃ i, value i = some E := by
  rw [Closure.isStd_iff_paper]
  constructor
  · rintro ⟨m, ns, ok⟩
    exact ⟨Encodable.encode (m, ns), by simpa [value, Encodable.encodek] using ok⟩
  · rintro ⟨i, ok⟩
    unfold value at ok
    cases h : (Encodable.decode i : Option (Nat × List Nat)) with
    | none => rw [h] at ok; cases ok
    | some p => rw [h] at ok; exact ⟨p.1, p.2, ok⟩

def code {n : Nat} (e : Closed n) := Nat.find ((represented e.val).mp e.property.1)

theorem value_code {n : Nat} (e : Closed n) : value (code e) = some e.val :=
  Nat.find_spec ((represented e.val).mp e.property.1)

def domain (n i : Nat) : Prop := ∃ E, value i = some E ∧ E ≤ child n ∧
  ∀ j, j < i → value j ≠ some E

theorem canonical {n : Nat} (e : Closed n) : domain n (code e) :=
  ⟨_, value_code e, e.property.2, fun _ => Nat.find_min ((represented e.val).mp e.property.1)⟩

theorem domain_iff {n i : Nat} : domain n i ↔ ∃ e : Closed n, code e = i := by
  constructor
  · rintro ⟨E, ok, le, least⟩
    let e : Closed n := ⟨E, (represented E).mpr ⟨i, ok⟩, le⟩
    exact ⟨e, le_antisymm (Nat.find_min' _ ok) (not_lt.mp fun h => least _ h (value_code e))⟩
  · rintro ⟨e, rfl⟩
    exact canonical e

/-- External program specification. No claim of computability follows merely
from these equations. The two decision procedures and actual well-order are
part of `Declared.Order`. -/
structure Exact (n : Nat) (Q : Declared.Order) : Prop where
  dom : ∀ i, Descent.inside standard Q.dom i ↔ domain n i
  rel : ∀ i j, domain n i → domain n j → ∀ E F, value i = some E → value j = some F →
    (standard Q.rel i j ↔ E < F)

abbrev Carrier (Q : Declared.Order) := {x // Descent.inside standard Q.dom x}

variable {n : Nat} {Q : Declared.Order}

def Exact.embedding (h : Exact n Q) : Codes n Q where
  toFun e := ⟨code e, (h.dom _).mpr (canonical e)⟩
  inj' := by
    intro e f eq
    have hc : code e = code f := congrArg (fun x : Carrier Q => x.val) eq
    exact Subtype.ext (Option.some.inj ((value_code e).symm.trans
      ((congrArg value hc).trans (value_code f))))
  map_rel_iff' := fun {e f} => h.rel _ _ (canonical e) (canonical f) _ _ (value_code e) (value_code f)

theorem Exact.onto (h : Exact n Q) : Function.Surjective h.embedding := by
  intro x
  obtain ⟨e, eq⟩ := domain_iff.mp ((h.dom _).mp x.property)
  exact ⟨e, Subtype.ext eq⟩

theorem Exact.type_eq (h : Exact n Q) (w : IsWellOrder (Closed n) (· < ·)) :
    closedType n w = Q.otp := by
  let _ := Q.wo
  let iso : RelIso (α := Closed n) (β := Carrier Q) (· < ·)
      (fun x y => standard Q.rel x.val y.val) :=
    ⟨Equiv.ofBijective h.embedding ⟨h.embedding.injective, h.onto⟩, h.embedding.map_rel_iff⟩
  exact iso.ordinalType_congr

/-- The remaining inputs are per external index. Both specifications refer to
one and the same program, including its recursive domain. -/
theorem lower_K (perIndex : ∀ k, ∃ P, Exact k P ∧ Tested P) :
    ∃ w : IsWellOrder Below (· < ·), strictRank w ≤ Bare.pto Schema.KNamed := by
  have programs : Programs := by
    intro k
    obtain ⟨P, h, test⟩ := perIndex k
    exact ⟨P, ⟨h.embedding⟩, test⟩
  exact ⟨_, programs.lower_K⟩

#print axioms represented
#print axioms domain_iff
#print axioms Exact.embedding
#print axioms Exact.type_eq
#print axioms lower_K
end Histories
end R4Forest
