import R5WCodeWords
import R5WCodeSearch

/-! Only cofinally many layers need a proof and the dimension may vary. -/
set_option autoImplicit false
namespace R5WCode
open OmegaY.PTO OmegaY.PTO.Gap TBMS.Native TBMSY.BTBMS.NER WeakE R4Reverse
open Thin Reduct Ordinal R5KProgram.Finite
variable {m k : Nat} {D : Decoder m} {P : Programs m (check m)}

/-- Use induction in the restricted domain directly. -/
theorem Decoder.models (L : D.Linked P) (g : Checked P.tests) (h : D.SafeWords k) :
    AllModels k (P.guard g).dom (P.guard g).rel := by
  intro U V M
  letI : Nonempty (Num V) := ⟨(BareNumbers.numbers M.toHeadData).zero⟩
  have a := Bare.Reglue.arithmetic M.toHeadData
  exact ⟨P.linear g M.toHeadData,g.induction a (project L a (h V M))⟩

theorem Decoder.covers (h : D.SafeWords k) :
    ∃ Q, ValidOrder k Q ∧ R5Local.Steps (layer m) Q ∧ ∀ a : AtMost m,
      (seek m (check m) a.val.val).Dom := by
  obtain ⟨P,L⟩ := D.link
  obtain ⟨g⟩ := P.protect
  have ok : AllModels k (P.guard g).dom (P.guard g).rel := models L g h
  let T := P.guard g
  refine ⟨T.order ok,ok,?_,fun a => (T.seek_closed ok (total_check m)).mpr ⟨a,rfl⟩⟩
  refine ⟨fun x a => read m (check m) a.val = some x,
    ⟨⟨0,(T.inside 0).mpr rfl⟩,rfl⟩,?_⟩
  intro x a e y s
  obtain ⟨j,d,z,l⟩ := T.spec.extend (total_check m) e s
  exact ⟨⟨j,d⟩,z,l⟩

theorem cofinal (h : ∀ n, ∃ m k, n ≤ m ∧ ∃ D : Decoder m, D.SafeWords k) :
    R5Local.CoversLayers := by
  intro x
  obtain ⟨n,e⟩ := CertificateBridge.cofinal x.val x.property
  obtain ⟨m,k,nm,D,d⟩ := h n
  have l : prior x.val (layer m) ∨ x.val = layer m := by
    clear d D
    induction nm with
    | refl => exact e
    | step t ih =>
      rcases ih with a|a
      · left; unfold prior at *; exact _root_.trans a (Fn_lt_succ _)
      · rw [a]; exact .inl (Fn_lt_succ _)
  obtain ⟨Q,v,s,_⟩ := Decoder.covers d
  exact ⟨m,l,k,Q,v,s.embedding⟩

theorem iso_cofinal (h : ∀ n, ∃ m k, n ≤ m ∧ ∃ D : Decoder m, D.SafeWords k) :
    Nonempty (R5Local.belowF ≃r Before) := by
  letI := R5Local.localWO (cofinal h)
  exact type_eq.mp (R5Local.local_eq (cofinal h))

end R5WCode
