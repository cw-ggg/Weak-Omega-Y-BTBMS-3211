import R5WCodeModel

/-! Read a raw program test back to the standard domain before packaging
it as a declared order. This removes the circular dependence on `Order.wo`. -/
set_option autoImplicit false
namespace R5WCode
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OmegaY.PTO.Gap Thin Reduct

abbrev Points {N : Type} (W : Nat → N → N → Prop) (d : Option Nat) :=
  {x // Descent.inside W d x}

def edgeAt {N : Type} (W : Nat → N → N → Prop) (d : Option Nat) (r : Nat)
    (x y : Points W d) := W r x.val y.val

def AllModels (i : Nat) (d : Option Nat) (r : Nat) : Prop :=
  ∀ {U : Type} (V : Nat → U → U → Prop) (M : Thin.Model true i V),
    IsStrictTotalOrder _ (edgeAt (Eliminate.relation M.toHeadData) d r) ∧
    Descent.OnDomain (Eliminate.relation M.toHeadData) (Reals V) d r

variable {i r : Nat} {d : Option Nat}

theorem standard_wf (h : ∀ {U : Type} (V : Nat → U → U → Prop) (M : Thin.Model true i V),
    Descent.OnDomain (Eliminate.relation M.toHeadData) (Reals V) d r) :
    WellFounded (edgeAt standard d r) := by
  obtain ⟨U,V,M,⟨P⟩⟩ := Standard.placement i
  letI : Nonempty U := ⟨M.omega⟩
  obtain ⟨N,g⟩ := Eliminate.expanded M
  have m : ModelOf paBase (Eliminate.relation M.toHeadData) (Reals V) := by
    rw [← Eliminate.tests_eq]
    exact g.frame.aca
  letI : Nonempty (Num V) := g.frame.sorts.num
  have ti := P.lift d r (Readback.minima m (Declared.induction m (h V M)))
  have w : WellFounded (Declared.padded standard d r) :=
    ⟨ti (Acc _) trivial (fun _ ih => .intro _ ih)⟩
  exact (InvImage.wf Subtype.val w).mono fun a b => (Declared.within a.property b.property).mpr

theorem AllModels.wo (h : AllModels i d r) : IsWellOrder _ (edgeAt standard d r) where
  wf := standard_wf (i := i) (fun V M => (h V M).2)
  trichotomous := by
    obtain ⟨U,V,M,⟨P⟩⟩ := Standard.placement i
    intro x y a b
    let f := fun x : Points standard d => (⟨P.e x.val,(P.agree_dom d _).mpr x.property⟩ :
      Points (Eliminate.relation M.toHeadData) d)
    have eq := (h V M).1.trichotomous (f x) (f y)
      (fun e => a ((P.agree _ _ _).mp e)) (fun e => b ((P.agree _ _ _).mp e))
    exact Subtype.ext (P.e.injective (congrArg Subtype.val eq))

/-- A path is a single admitted real, with indices in the model's own numbers. -/
theorem onDomain_iff {U : Type} {V : Nat → U → U → Prop} (M : Thin.Model true i V) :
    let W := Eliminate.relation M.toHeadData
    Descent.OnDomain W (Reals V) d r ↔
      ¬ ∃ A, Reals V A ∧ Descent.Path W (Descent.restrict W d r) A := by
  letI : Nonempty U := ⟨M.omega⟩
  obtain ⟨N,g⟩ := Eliminate.expanded M
  have m : ModelOf paBase (Eliminate.relation M.toHeadData) (Reals V) := by
    rw [← Eliminate.tests_eq]; exact g.frame.aca
  letI : Nonempty (Num V) := g.frame.sorts.num
  intro W
  rw [← Descent.domain_iff (ρ := fun _ => Classical.arbitrary (Num V))
    (η := fun _ _ => False) m d r,Formula.Real,Descent.descending_real]

end R5WCode
