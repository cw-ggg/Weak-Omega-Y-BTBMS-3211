import R5WFreezeWindow
import R5WPricesSchedule
import R5WKeysPanel
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WFreeze.Safe
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WInternal R5WChanges R5WPrices
open HeadClock R5WRegister R5WDescent R5WChoose R5WLogic
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A C : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {n : ℕ} (D : R5WCode.Decoder n) (names : BareRun.Named H)
  [LinearOrder A] [LinearOrder C] (P : R5WKeys.Parts H A C)
  {x y : X → Old V} {i j u : X → Num V}

include names in
theorem letters (a : Term H Γ (old ∘ x)) (b : Term H Γ (old ∘ y))
    (l : Calc H Γ i) (r : Calc H Γ j) (k : Calc H Γ u) :
    R5WKeys.PairTest H Γ (fun z => normal R D H P.height (x z) (i z) (u z))
      (fun z => normal R D H P.height (y z) (j z) (u z)) := by
  have p := index_def R D names a l k
  have q := index_def R D names b r k
  have h : R5WKeys.PairTest H Γ (fun z => P.height (x z) (index R D H (x z) (i z) (u z)))
      (fun z => P.height (y z) (index R D H (y z) (j z) (u z))) :=
    ⟨P.height_lt a b p q,P.height_lt b a q p⟩
  have w := h.pad (R5WKeys.lt_test R names k (R5WPrices.size_def R D names a l))
    (R5WKeys.lt_test R names k (R5WPrices.size_def R D names b r))
  simp only [form]
  convert w using 1 <;> funext v <;> split <;> simp_all

variable {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)]
  {L : ∀ i, R5WClock.LocalOrder H (G i)} {B : R5WChart.Rows H} {W : R5WChart.Groups B L} {z : A}

/- Read any normal word against the fixed physical prefix y. Off the
selected domain the same formula still gives a total comparison test. -/
include names in
theorem thresholds (a : R5WPrices.Paid R W z)
    (eq : ∀ x : B.Occ, a.full x = normal R D H P.height x.val.1 (R.S x.val.2)) : Thresholds W := by
  intro y b
  let Γ := up {old (V := V)} (nat (V := V))
  let x := fun v : Old V × Num V => normal R D H P.height v.1 (R.S v.2)
  let t := fun _ : Old V × Num V => normal R D H P.height y.val.1 (R.S y.val.2)
  have d : Term H {old} (old (V := V)) := .inl rfl
  have l : Calc H Γ (fun v => R.S v.2) := R5WKeys.apply_test R names Raw.PR.id.succ
    (Eval.number H (a := Prod.snd) (Term.snd H _ _))
  have u := letters R D names P (x := fun v : (Old V × Num V) × Num V => v.1.1)
    (y := fun _ => y.val.1) ((d.fst nat).fst nat) (Term.const H (.old y.val.1.property))
    (l.fst nat) (Eval.constant H (R.S y.val.2)) (Eval.number H (a := Prod.snd) (Term.snd H _ _))
  have lt := R5WKeys.PairTest.first R names (s := x) (t := t) u
  have same := R5WKeys.PairTest.all_eq H (s := x) (t := t) u
  refine ⟨_,lt.or (same.and (Def.constProp H (b = true))),fun v => ?_⟩
  rw [a.compare,a.same,eq v,eq y]
end
end R5WFreeze.Safe
