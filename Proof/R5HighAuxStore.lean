import R5HighAuxDef
import OneYTruth.Gap.ScriptReads

/-! 在旧部中编码查询，在外层以一个类对象记录一行的全部实参。 -/
set_option autoImplicit false
namespace R5HighAux.Old
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux Function
open Thin Reduct HeadClock.OldDef
variable {K r : ℕ} {B : Base} {N R O : Type}
  {C : Frame K (r+1) 2 N R O} {A : SetTree.Arithmetic C.test C.sets}

noncomputable def address (B : Base) (t : Time K B) (x z : Obj B) :=
  Script.bundle B (sums B t) (HeadClock.NameCode.pair B.H x z)

def Stored (B : Base) (T : Obj B → Oracle K r B) : Prop :=
  ∀ i, ∃ y : B.U, ∀ (t : Time K B) x z, Mem B.V (address B t x z).val y ↔ T z i t x

theorem image (G : Aux.Copy B.H C A) {k : ℕ} (u : Fin k → Obj B) (z : Obj B) :
    G.j (Script.bundle B u z) = Script.wrap (G.j ∘ u) (G.j z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Script.bundle,Script.wrap,G.pair (HeadClock.NameCode.pair_spec _ _ _),ih]
    rfl

variable [LinearOrder O] [Nonempty N] [Nonempty R] [Nonempty O]
  {P : Tables K r} (h : Good C (signature P)) (L : Tower.HeadClass C A)

noncomputable abbrev base : Base := ⟨_,L.rel h,L.head h⟩

theorem stored (d : O) : Stored (base h L) (result (B:=base h L) h (L.inside h) d) := by
  intro i
  let G : Aux.Copy (base h L).H C A := L.inside h
  obtain ⟨y,f⟩ := row_class (A:=A) h (firstRow P) d i
  have im (z : Obj (base h L)) : z.val = Sum.inl (G.j z) := by
    exact congrArg Subtype.val ((L.copy _).apply_symm_apply z).symm
  refine ⟨y,fun t x z => ?_⟩
  rw [im,address,image G,G.pair (HeadClock.NameCode.pair_spec _ _ _)]
  exact f (G.j ∘ sums (base h L) t) (G.j x) (G.j z)

theorem pack (rangeL : ∀ x, SetTree.Build.L x ↔ ∃ y, (L.inside h).j y = x) :
    ∃ T : Obj (base h L) → Oracle K r (base h L),
      Stored (base h L) T ∧ ∀ z, Solves P z (T z) := by
  let d := Classical.arbitrary O
  exact ⟨_,stored h L d,solution (B:=base h L) h (L.inside h) d rangeL⟩

#print axioms stored
#print axioms pack
end R5HighAux.Old
