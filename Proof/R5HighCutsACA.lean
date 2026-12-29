import R5HighCutsRank

/-! Arithmetic comprehension inside the head, using one old graph per program test. -/
set_option autoImplicit false
namespace OmegaY.PTO.Gap.Thin.RankTransfer
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function Readback
open NatPlus (wObj)
variable {U N : Type} {V : ℕ → U → U → Prop} {W : ℕ → N → N → Prop}
  {D : (N → Prop) → Prop} {H : HeadData V}

namespace OldReals
local notation "ι" => OldInduction.old

structure Fits (H : HeadData V) (i : ℕ) (σ : ℕ → Old V) (ρ : ℕ → Num V)
    (η : ℕ → Num V → Prop) : Prop where
  one : σ 1 = wObj H
  num : ∀ x, σ (Delta.slot i (nv x)) = ι H (ρ x)
  sets : ∀ A x, Mem (part V) (ι H x) (σ (Delta.slot i (sv A))) ↔ η A x
  tests : ∀ t x y, Graph.Entry (part V) (σ (Delta.test t)) (ι H x) (ι H y) ↔
    Eliminate.relation H t x y

variable {i : ℕ} {σ : ℕ → Old V} {ρ : ℕ → Num V} {η : ℕ → Num V → Prop}

theorem Fits.step (h : Fits H i σ ρ η) (j : ℕ) (x : Num V) :
    Fits H i (update σ (Delta.slot i (nv j)) (ι H x)) (update ρ j x) η := by
  constructor
  · rw [update_of_ne (show 1 ≠ Delta.slot i (nv j) by unfold Delta.slot; split <;> omega),h.one]
  · intro k
    by_cases e : k = j
    · subst k; simp only [update_self]
    rw [update_of_ne (show Delta.slot i (nv k) ≠ Delta.slot i (nv j) from
      (Delta.inj i).ne (by unfold nv; omega)),update_of_ne e,h.num]
  · intro A y
    rw [update_of_ne (show Delta.slot i (sv A) ≠ Delta.slot i (nv j) from
      (Delta.inj i).ne (by unfold nv sv; omega)),h.sets]
  intro t a b
  rw [update_of_ne (show Delta.test t ≠ Delta.slot i (nv j) by
    unfold Delta.test Delta.slot; split <;> omega),h.tests]

theorem Fits.correct {p : Formula} (a : p.arith) (h : Fits H i σ ρ η) :
    (Delta.matrix i p).Real (part V) (fun _ => True) σ (fun _ _ => False) ↔
      p.Real (Eliminate.relation H) (OldReals H) ρ η := by
  induction p generalizing σ ρ with
  | eq => simp only [Delta.matrix,Real,h.num,(OldInduction.old_inj H).eq_iff]
  | mem => rw [Delta.matrix,bel,Real,h.num,Real]; exact h.sets _ _
  | rel => rw [Delta.matrix,Delta.entry_real (Delta.clean_test _) (Delta.clean_slot _ _)
      (Delta.clean_slot _ _),h.num,h.num,Real,h.tests]
  | neg _ ih => exact not_congr (ih a h)
  | and _ _ ih jh => exact and_congr (ih a.1 h) (jh a.2 h)
  | ex j p ih =>
    rw [Delta.matrix,bounded,Real,Real]
    simp only [Real,bel,update_self,update_of_ne (show 1 ≠ Delta.slot i (nv j) by
      unfold Delta.slot; split <;> omega),h.one]
    constructor
    · rintro ⟨x,m,b⟩
      obtain ⟨z,rfl⟩ := NatPlus.numbers H x m
      exact ⟨z,(ih a (h.step j z)).mp b⟩
    rintro ⟨z,b⟩
    exact ⟨_,NatPlus.mem H z,(ih a (h.step j z)).mpr b⟩
  | exSet => exact a.elim

theorem separate {p : Formula} (a : p.arith) (k : ∀ j, OldReals H (η j)) :
    OldReals H (fun x => p.Real (Eliminate.relation H) (OldReals H) (update ρ i x) η) := by
  choose s _ hs using k
  choose g hg using fun t => TestGraphs.relation H.model (BareRun.formula t) (wObj H)
  let u (j : ℕ) := if j % 2 = 1 then ι H (ρ ((j-1)/2)) else s ((j-2)/2)
  let τ (j : ℕ) := if j = 1 then wObj H else
    if j % 2 = 1 then g ((j-9)/2) else u ((j-8)/2)
  have fit (x) : Fits H i (update τ 0 (ι H x)) (update ρ i x) η := by
    constructor
    · simp [τ]
    · intro j
      by_cases e : j = i
      · simp [e,Delta.slot]
      rw [Delta.slot,if_neg (show nv j ≠ nv i by unfold nv; omega)]
      simp (disch := omega) only [nv,τ,u,update_of_ne,if_neg,if_pos,
        show (2*(2*j+1)+8-8)/2 = 2*j+1 by omega, show (2*j+1-1)/2 = j by omega]
    · intro j y
      rw [Delta.slot,if_neg (show sv j ≠ nv i by unfold sv nv; omega)]
      simpa (disch := omega) only [sv,τ,u,update_of_ne,if_neg,if_pos,
        show (2*(2*j+2)+8-8)/2 = 2*j+2 by omega,show (2*j+2-2)/2 = j by omega] using hs j y
    intro t y z
    simp (disch := omega) only [Delta.test,τ,update_of_ne,if_neg,if_pos,
      show (2*t+9-9)/2 = t by omega,hg,NatPlus.mem,true_and,Eliminate.relation]
  obtain ⟨v,hv⟩ := H.model.separate _ (HeadBackground.weaken (Delta.small i p))
    (Delta.fresh i p) τ (fun _ _ => False)
  refine ⟨v,fun z m => ((hv z).mp m).1,fun x => ?_⟩
  exact (hv _).trans ((and_iff_right (NatPlus.mem H x)).trans ((fit x).correct a))

theorem compl {A : Num V → Prop} (a : OldReals H A) : OldReals H (fun i => ¬A i) := by
  have d := separate (H := H) (i := 0) (p := .neg (.mem 0 0)) (ρ := fun _ =>
    (BareNumbers.numbers H).zero) (η := fun _ => A) (by trivial) (fun _ => a)
  simpa only [Real,update_self] using d

theorem order (H : HeadData V) (x y : Num V) :
    Eliminate.relation H lessIndex x y ↔ Mem (part V) (ι H x) (ι H y) := by
  refine (BareRun.correct (BareRun.canonical H) lessIndex x y).trans ?_
  rw [BareRun.order]
  rfl

theorem induction (H : HeadData V) : Induct (OldReals H) (Eliminate.relation H lessIndex) := by
  intro A a step i
  obtain ⟨s,sub,v⟩ := a.compl
  by_contra bad
  obtain ⟨z,m,h⟩ := (HeadBackground.head H.model).regular s ⟨_,(v i).mpr bad⟩
  obtain ⟨j,rfl⟩ := NatPlus.numbers H z (sub _ m)
  exact (v j).mp m (step j fun k l => Classical.byContradiction fun b =>
    h _ ((order H k j).mp l) ((v k).mpr b))

/-- The number tests are evaluated by the pure programs of this head.
The real sort consists of its actual subsets of omega. -/
theorem aca (H : HeadData V) : ModelOf paBase (Eliminate.relation H) (OldReals H) := by
  refine ⟨⟨fun _ => True,wObj H,fun _ h => h,fun i => iff_true_intro (NatPlus.mem H i)⟩,?_⟩
  intro p h
  cases h with
  | number h =>
    have e : Eliminate.relation H = KitEval.tests (BareRun.kit (BareRun.canonical H)) :=
      funext fun t => funext fun x => funext fun y =>
        propext (BareRun.correct (BareRun.canonical H) t x y)
    rw [e]
    exact BareRun.laws (BareRun.canonical H) _ _ h
  | induction => exact induction_valid (induction H)
  | @comp p x X hp fresh =>
    intro ρ η hη
    refine ⟨_,separate (i := x) (ρ := ρ) hp hη,?_⟩
    rw [real_all]
    intro y
    simp only [Real,real_imp,update_self,real_updateSet fresh]
    exact ⟨fun h => h,fun h => h⟩
end OldReals

theorem oldMinima_iff_noPath (H : HeadData V) (d : Option ℕ) (r : ℕ) :
    OldMinima H (Declared.padded (Eliminate.relation H) d r) ↔
    ¬ ∃ A, OldReals H A ∧ Descent.Path (Eliminate.relation H)
      (Descent.restrict (Eliminate.relation H) d r) A := by
  let z := (BareNumbers.numbers H).zero
  letI : Nonempty (Num V) := ⟨z⟩
  have m := OldReals.aca H
  have eq := Descent.descent_iff (ρ := fun _ => z) (η := fun _ _ => False) m d r
  rw [Real,Descent.descending_real] at eq
  rw [eq]
  constructor
  · intro l P h step i
    by_contra bad
    obtain ⟨j,b,u⟩ := l _ h.compl ⟨i,bad⟩
    exact b (step j fun k e => Classical.byContradiction
      (u k ((Declared.within e.1 e.2.1).mpr e.2.2)))
  exact fun h => minima m (Declared.induction m ((Descent.restrict_iff m d r).mp h))

theorem Placement.liftNoPath (P : Placement H W D) (d : Option ℕ) (r : ℕ)
    (h : ¬ ∃ A, OldReals H A ∧ Descent.Path (Eliminate.relation H)
      (Descent.restrict (Eliminate.relation H) d r) A) :
    Induct D (Declared.padded W d r) :=
  P.liftOld d r ((oldMinima_iff_noPath H d r).mpr h)

#print axioms OldReals.aca
#print axioms oldMinima_iff_noPath
#print axioms Placement.liftNoPath
end OmegaY.PTO.Gap.Thin.RankTransfer
