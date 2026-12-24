import R5WKeysPaid
import R5WFreezeBare
import R5WPricesRun
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace R5WKeys
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool R5WFreeze R5WChanges Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder A] [LinearOrder B]
open R5WChart (grid)
open R5KProgram R5WHistory R5WCode
variable {n : ℕ} {K : Type} [LinearOrder K] {u : Num V → Old V} {M : Thin.Model true (n+1) V}
  {Q : Raw (Tests V)} (names : BareRun.Named M.toHeadData) (ad : Admissible M.toHeadData u)
  (k : Keys V K) (p : Ranking M.toHeadData)
  (h : letI := numOrder M.toHeadData; KeyDecode.Numbers Q)
  (J : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    R4Forest.Tails (Num V) (Old V))
  (adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    J.admissible = Admissible M.toHeadData)

local notation "Z" => bareSetup R names ad k p h J adm
local notation "Y" => selected R names ad k p h J adm
local notation "B₀" => R5WChart.Rows.bare (grid M) (rows R names)

theorem bareMatch : Matches R names ad (B₀) k (Z) := ⟨rfl,rfl,rfl⟩

theorem barePhysical : R5WFreeze.Physical R (B₀) where
  first x _ _ l _ a := by
    refine Eq.trans ?_ (R5WFreeze.init R names l a)
    let scan := (B₀)
    letI := numOrder M.toHeadData
    have w (i) := (scan.slot (R5WChart.first _) x i).trans
      ((and_congr Iff.rfl (R5WChart.first_due _ _)).trans lt_min_iff.symm)
    exact le_antisymm (le_of_not_gt fun l => ((w _).mp l).false) (le_of_not_gt fun l => ((w _).mpr l).false)

theorem selectedBound (x : Old V) : (Y).len x ≤ lengthAt R M.toHeadData x := by
  change (if R5WChart.pickedAt (Z) (execute M (Z)).choose x then (rows R names).len x
    else (rows R names).clear x) ≤ _
  split
  · exact le_rfl
  apply le_of_not_gt
  intro e
  have w := (num_order names _ _ R.less).mpr e
  have bound := (rows R names).le x
  letI := numOrder M.toHeadData
  exact bound.not_gt w

variable {D : Decoder n} {T : BitTest (good n)} {d : Num V → Num V}
  (src : Source R D d) (pool : ∀ i, R5WBlocks.member M.toHeadData R d (u i))
  (cert : Certified D T) (test : ∀ i, Profile R (d i))
  {P : Parts M.toHeadData A B} {ord : TextOrder R M.toHeadData A} (s : R5WPrices.Sound R D)
  (c : Complete R ord P) (r : Reads R P k)
  {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)] {L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)}
  (W : R5WChart.Groups (selected R names ad k p h J adm) L) (price : ∀ i, R5WLogic.Prices (L i))

include src pool cert test

theorem selectedPhysical (x : (Y).Occ) : R5WPrices.Physical R D M.toHeadData x.val.1 := by
  have run := (execute M (Z)).choose_spec.1
  have m := (R5WChart.trim_iff (rows R names) (Z) (execute M (Z)).choose _ _).mp x.property
  exact old_price (bareMatch R names ad k p h J adm) (barePhysical R names) run src pool cert test
    (earlier _ run (R5WChanges.present run m.1))

include names ad k p h J adm s c W price in
theorem selectedValid :
    let S₁ := R5WFreeze.setup R names ad k p h J adm W price
    Valid R (W.scan (grid M) price) P (S₁.actual (view V (execute M S₁).choose)) := by
  intro S₁
  have ma := R5WFreeze.same R names ad k p h J adm W price
  have ph := R5WFreeze.first R names ad k p h J adm W price
  have ex := (execute M S₁).choose_spec.1
  exact live_valid ma ph ex src pool cert test s c (selectedBound R names ad k p h J adm)

open R5WPrices (Trim pureZero Archive)
variable {C : Type} [LinearOrder C] (b : Checked R D) (t : Trim ord (pureZero s names) C)
  (a : Archive (R5WPrices.selectedAudit s b c t (selectedPhysical R names ad k p h J adm src pool cert test)) L)

include names ad k p h J adm s c r b t a in
theorem selectedPanel :
    let S₁ := R5WFreeze.setup R names ad k p h J adm a.groups price
    let f := R5WFreeze.same R names ad k p h J adm a.groups price
    ∃ v : Valid R (a.groups.scan (grid M) price) P (S₁.actual (view V (execute M S₁).choose)),
      PhysicalRow (panel _ f r v) ∧ Nonempty (∀ e, R5WChanges.Prices (panel _ f r v) e) := by
  intro S₁ f
  have run := (execute M S₁).choose_spec.1
  have q := R5WFreeze.first R names ad k p h J adm a.groups price
  have v := selectedValid R names ad k p h J adm src pool cert test s c a.groups price
  refine ⟨v,physicalRow f r v,⟨fun e => a.prices price r v e ?_ ?_⟩⟩
  · intro x mem
    have y := old_price f q run src pool cert test (earlier _ run mem)
    exact R5WPrices.read s c y.ordered y.logged
  exact fun x _ i _ => R5WPrices.zero_at s c names b t x i

end
end R5WKeys
