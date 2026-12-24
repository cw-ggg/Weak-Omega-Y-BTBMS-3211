import R4ValidityGenerated

/-! The image is an actual closed initial segment in the full archive order. -/
set_option autoImplicit false
namespace R4Validity
open BTBMS TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw WeakE

/-- The zero-based form of `(0)(1^(2,2)(3,2)(4))`. -/
def endpoint : Forest := .node [[],[(0,.node [
  [(1,.empty),(1,.empty)],[(2,.empty),(1,.empty)],[(3,.empty)]])]]

theorem enc_endpoint : enc endpoint = E := by
  simp only [endpoint, enc_node, List.map_cons, List.map_nil, col, cell, enc_empty]
  rfl

theorem endpoint_std : IsStd endpoint := (std_iff _).mpr (enc_endpoint ▸ generatedE)

/-- A smaller cap than `L₃` itself. Its sole inner column has three entries. -/
def cap : Forest := .node [[],[(0,.node [[(1,.empty),(1,.empty),(1,.empty)]])]]

theorem cap_step : BTBMS.expand (seed 3) 2 = some cap := by
  have raw : Raw.fs (limitChild 3) 2 = some (enc cap) := by
    simp only [cap, enc_node, List.map_cons, List.map_nil, col, cell, enc_empty]
    decide +kernel
  rw [← enc_seed, fs_eq (Closure.std_inL (.seed 3))] at raw
  obtain ⟨a,h,eq⟩ := Option.map_eq_some_iff.mp raw
  exact enc_injective eq ▸ h

theorem cap_std : IsStd cap := IsStd.expand 2 (.seed 3) cap_step

theorem endpoint_lt_cap : endpoint < cap := by decide +kernel

theorem cap_lt_seed : cap < seed 3 := by decide +kernel

noncomputable def read (x : Segment) : BTBMS.Std :=
  let h := (generated_iff x.val).mp x.property.1
  ⟨h.choose, h.choose_spec.1⟩

theorem read_eq (x : Segment) : enc (read x).1 = x.val :=
  ((generated_iff x.val).mp x.property.1).choose_spec.2

theorem read_le (x : Segment) : (read x).1 ≤ endpoint := by
  rcases x.property.2 with lt|eq
  · exact le_of_lt ((lt_iff _ _).mp (by rw [read_eq, enc_endpoint]; exact lt))
  · exact le_of_eq (enc_injective ((read_eq x).trans (eq.trans enc_endpoint.symm)))

theorem read_top : (read topPoint).1 = endpoint :=
  enc_injective ((read_eq topPoint).trans enc_endpoint.symm)

theorem read_lt_iff (x y : Segment) : BTBMS.Std.lt (read x) (read y) ↔ prior x y := by
  rw [BTBMS.Std.lt, ← lt_iff, read_eq, read_eq]; rfl

theorem read_range (b : BTBMS.Std) : (∃ x, read x = b) ↔ b.1 ≤ endpoint := by
  constructor
  · rintro ⟨x,rfl⟩; exact read_le x
  · intro h
    have hx : ExprLt (enc b.1) E ∨ enc b.1 = E := by
      rw [← enc_endpoint]
      exact h.lt_or_eq.imp (lt_iff _ _).mpr (congrArg enc)
    let x : Segment := ⟨enc b.1,generated_of_std b.2,hx⟩
    exact ⟨x,Subtype.ext (enc_injective (read_eq x))⟩

noncomputable def initial : InitialSeg prior BTBMS.Std.lt where
  toFun := read
  inj' := by
    intro x y h
    apply Subtype.ext
    rw [← read_eq x, ← read_eq y, h]
  map_rel_iff' := read_lt_iff _ _
  mem_range_of_rel' := by
    intro x b h
    exact (read_range b).mpr (le_trans (le_of_lt (show b.1 < (read x).1 from h)) (read_le x))

theorem rank_eq [IsWellOrder BTBMS.Std BTBMS.Std.lt] (x : Segment) :
    letI := initial.toRelEmbedding.isWellOrder
    rank x = Ordinal.typein BTBMS.Std.lt (read x) := by
  letI := initial.toRelEmbedding.isWellOrder
  exact (Ordinal.typein_apply initial x).symm

/-- Local accessibility suffices, even when no global well-order is given. -/
theorem of_endpoint (h : Acc BTBMS.Std.lt (read topPoint)) : IsWellOrder Segment prior where
  wf := by
    constructor
    intro x
    have a : Acc BTBMS.Std.lt (read x) := by
      have le := read_le x
      rw [← read_top] at le
      rcases le.lt_or_eq with l|eq
      · exact h.inv l
      · have : read x = read topPoint := Subtype.ext eq
        exact this.symm ▸ h
    exact Subrelation.accessible (fun {u v} huv => (read_lt_iff u v).mpr huv)
      (InvImage.accessible read a)
  trichotomous := by
    intro x y h g
    apply initial.injective
    exact Subtype.ext (le_antisymm (not_lt.mp (fun t => g ((read_lt_iff _ _).mp t)))
      (not_lt.mp (fun t => h ((read_lt_iff _ _).mp t))))

#print axioms cap_step
#print axioms endpoint_std
#print axioms endpoint_lt_cap
#print axioms cap_lt_seed
#print axioms initial
#print axioms rank_eq
#print axioms of_endpoint
end R4Validity
