import R4ForestQB

/-! External rank transfer from the separate closed segments. -/
set_option autoImplicit false
namespace R4Forest
open BTBMS BTBMS.Scan

abbrev Closed (n : Nat) := { B : Forest // IsStd B ∧ B ≤ child n }
abbrev Below := { B : Forest // IsStd B ∧ B < qb }

def inclusion (n : Nat) : InitialSeg (α := Closed n) (β := Below) (· < ·) (· < ·) where
  toFun a := ⟨a.1, a.2.1, lt_of_le_of_lt a.2.2 (child_spec n).2.2⟩
  inj' _ _ h := Subtype.ext (congrArg (fun x : Below => x.val) h)
  map_rel_iff' := Iff.rfl
  mem_range_of_rel' a b lt := ⟨⟨b.1, b.2.1, le_trans (show b.1 < a.1 from lt).le a.2.2⟩, rfl⟩

/-- `Below` is proved well-founded from the closed segments alone. -/
theorem belowWO (w : ∀ n, IsWellOrder (Closed n) (· < ·)) : IsWellOrder Below (· < ·) where
  trichotomous := fun a b h₁ h₂ => le_antisymm (not_lt.mp h₂) (not_lt.mp h₁)
  wf := by
    constructor
    intro b
    let n := mu b.1 + 1
    let a : Closed n := ⟨b.1, b.2.1, (qb_cover b.2.1 b.2.2).le⟩
    let _ := w n
    have fib : Relation.Fibration (α := Closed n) (β := Below) (· < ·) (· < ·) (inclusion n) := by
      intro x y h
      obtain ⟨z, rfl⟩ := (inclusion n).mem_range_of_rel h
      exact ⟨z, (inclusion n).map_rel_iff.mp h, rfl⟩
    exact Acc.of_fibration _ fib (IsWellFounded.apply _ a)

noncomputable def closedType (n : Nat) (w : IsWellOrder (Closed n) (· < ·)) : Ordinal :=
  @Ordinal.type (Closed n) (· < ·) w

noncomputable def strictRank (w : IsWellOrder Below (· < ·)) : Ordinal :=
  @Ordinal.type Below (· < ·) w

/-- A strict initial segment is exhausted by the closed child segments. -/
theorem rank_eq (w : ∀ n, IsWellOrder (Closed n) (· < ·)) :
    strictRank (belowWO w) = ⨆ n, closedType n (w n) := by
  let _ := belowWO w
  apply le_antisymm
  · apply le_of_forall_lt
    intro t ht
    obtain ⟨b, rfl⟩ := Ordinal.typein_surj (α := Below) (· < ·) ht
    let n := mu b.1 + 1
    let a : Closed n := ⟨b.1, b.2.1, (qb_cover b.2.1 b.2.2).le⟩
    let _ := w n
    change Ordinal.typein (α := Below) (· < ·) (inclusion n a) < _
    rw [Ordinal.typein_apply]
    exact lt_of_lt_of_le (Ordinal.typein_lt_type _ a)
      (Ordinal.le_iSup (fun k => closedType k (w k)) n)
  · apply Ordinal.iSup_le
    intro n
    let _ := w n
    exact (inclusion n).ordinal_type_le

/-- `P` may be the external supremum of the recursive well-orders proved in K. -/
theorem lower {P : Ordinal} (w : ∀ n, IsWellOrder (Closed n) (· < ·))
    (each : ∀ n, closedType n (w n) ≤ P) : strictRank (belowWO w) ≤ P := by
  rw [rank_eq w]
  exact Ordinal.iSup_le each

#print axioms belowWO
#print axioms rank_eq
#print axioms lower
end R4Forest
