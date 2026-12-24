import R5WChooseMerge
import R5WRead

/-! The readback theorem with generated names, columns, and carrier. -/
set_option autoImplicit false
namespace R5WChoose
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder E] {C : Events V E} [LinearOrder K]
  {T : E → Fibre H K S} {β : E → Label H} {A : Raw (Tests V)}
variable {ex : Bool} {i : ℕ} {L J : Type}

/-- Uniqueness uses only the two old graphs and the first unequal coordinate. -/
theorem unique (h : letI := numOrder H; KeyDecode.Numbers A) (p : Ranking H)
    (B : Fibre H K S) (a : Label H) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ D : Tails (Num V) (Old V), D.admissible = Admissible H →
    ∀ u v, Best B D p.rank a u → Best B D p.rank a v → u = v := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm u v x y
  have pr := priority p h D (by rw [adm]; exact fun _ r => r)
  funext n
  by_contra ne
  obtain ⟨k,_,diff,same⟩ := pr.first u v x.valid.1 y.valid.1 n ne
  exact diff (p.injective (le_antisymm (x.improves y.valid k same)
    (y.improves x.valid k (fun j lt => (same j lt).symm))))

theorem same_tails {I R : Type} [LinearOrder I] [OrderBot I] {D F : Tails I R}
    (a : D.admissible = F.admissible) (b : D.shift = F.shift) : D = F := by
  cases D; cases F; dsimp at a b; subst_vars; rfl

variable [LinearOrder S] [LinearOrder L] [LinearOrder J]

/-- First compute the initial column. After the retention bits are specified
and the intersection recurrence holds, compute the carrier. Once the physical
laws are supplied, compute all permanently retained columns. Only then apply
limit closure and the original one-mother and comparison laws. -/
theorem noSeed (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A) (mix : NatPlus.Mixed M.toHeadData A)
    {T : E → Fibre M.toHeadData K S} (w : TableData C T) (p : Ranking M.toHeadData)
    (s : Traces M T p) (size : ∀ e x y, p.rank x ≤ p.rank y → (T e).size x ≤ (T e).size y)
    (m : Stamped C) (cuts : Cursors M.toHeadData T) (first last : E)
    (bottom : ∀ e, first ≤ e) (top : ∀ e, e ≤ last)
    (spent : ∀ r, (T last).member r → (T last).name r = ⊥)
    (closed : Table (Old V) Unit L J) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∃ D : Tails (Num V) (Old V), ∃ β d, D.admissible = Admissible M.toHeadData ∧
      D.shift = (PA.numbers A).plus ∧ Nonempty (FirstNames M.toHeadData C β) ∧ Readable C d ∧
      ∀ kept : O M.toHeadData → E → Prop,
        Def V (up {C.code} mark) (fun z => kept z.2 z.1) →
        (∀ e, Nonempty (Set.Iio e) → ∀ r, (T e).member r ↔ ∀ g, g < e → Taken D p A T β kept g r) →
        ∃ c : Carrier T, c.chosen = Taken D p A T β kept ∧ Initial C c β D p d ∧
        (∀ e y, c.chosen e y → β e ≤ (T e).name y) ∧
        ∀ (slots : Slots M.toHeadData) (R : Register C c slots β), R.kept = kept →
        (∀ u t, u < t → (∀ g, g < t → g ≤ u) → Shift (T u) (T t) (β u)) →
        (∀ a, (∀ e, kept a e) → ∀ u e, u < e → (∀ g, g < e → g ≤ u) → Shift (T u) (T e) ↑a) →
        (∀ a, (∀ e, kept a e) → ∀ u e, u < e → (∀ g, g < e → g ≤ u) → ∀ r, c.chosen u r →
          (T u).name r = ↑a → β e ≤ (T e).name r → (T e).name r < ↑a →
          ∃ z, c.chosen e z ∧ (T e).name z = (T e).name r ∧
            (T e).key r < (T e).key z ∧ (T e).size r < (T e).size z) →
        ∃ q : ∀ a, (∀ e, kept a e) → Local C c β D p a,
          ClosedAtLimits M.toHeadData d →
          (∀ a k, ClosedAtLimits M.toHeadData (q a k).out) →
          R5WRead.Bodies R D closed first last →
          ¬ ∃ a v, Admissible M.toHeadData v ∧
            (∀ n, (T first).member (v n) ∧ (T first).name (v n) = a) ∧ StrictAnti ((T first).key ∘ v) := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  obtain ⟨D,β,d,adm,shift,⟨b⟩,read,setup⟩ := assemble M names h mix w p s
  refine ⟨D,β,d,adm,shift,⟨b⟩,read,fun kept k inter => ?_⟩
  obtain ⟨c,eq,init,low⟩ := (setup kept k).2 inter
  refine ⟨c,eq,init,low,fun slots R same move change send => ?_⟩
  have data (a) (active : ∀ e, kept a e) : Nonempty (Local C c β D p a) :=
    retainedColumn names h w s size a active (change a active) D adm c eq (send a active)
  let q := fun a active => Classical.choice (data a active)
  refine ⟨q,fun endD endQ bodies => ?_⟩
  apply R5WRead.noSeed M names h mix m R cuts p b first last bottom top spent move closed
  intro F ad sh
  obtain rfl : F = D := same_tails (ad.trans adm.symm) (sh.trans shift.symm)
  refine ⟨⟨d,init,endD⟩,fun a active => ?_,bodies⟩
  rw [same] at active
  exact ⟨q a active,endQ a active⟩

#print axioms unique
#print axioms noSeed
end R5WChoose
