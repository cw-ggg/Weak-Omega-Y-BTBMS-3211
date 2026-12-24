import R5WSampleOld
import R5WSample

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5WSample
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {A : Raw (Tests V)} {d : Num V → Old V}
open R5WChart
variable {n : ℕ} {M : Thin.Model true (n+1) V} {K S X : Type} [LinearOrder K]
  {F : Source M.toHeadData n X} {D : Five M.toHeadData (n+2)}
  {P : Setup (events F D) M.toHeadData n K S} {t : Event F} {g : U}

def PaidInput (P : Setup (events F D) M.toHeadData n K S) (g : U) :=
  ∀ t, (∃ x, t = paid F x false) ∨ t = last F →
    Nonempty (Set.Iio t) → (∀ i, i < t → ∃ l, i < l ∧ l < t) →
    ¬ Wide M.toHeadData (events F D) t →
    ∃ p : Num V → Set.Iio t, ReadableAt D p ∧ Cofinal M.toHeadData p ∧ LocalSource P g p

def FirstInput (P : Setup (events F D) M.toHeadData n K S) (g : U) :=
  LocalSource P g (rightCut F)

theorem common {Y : Type} {G : Source M.toHeadData n Y}
    {B : Setup (events G D) M.toHeadData n K S} {j : U}
    (c : Common B P) (r : B.run j) (s : P.run g) :
    FirstInput B j ↔ FirstInput P g := by
  have eq : Bit B j (rightCut G) = Bit P g (rightCut F) := by
    funext i
    exact (c.same r s (e := bareDue G i) (f := bareDue F i) (bare_before _ _).le (bare_value G F i)).2
  exact or_congr (same_steps c r s) (iff_of_eq (congrArg CoversLoss eq))

end R5WSample

namespace R5WSample
open R5WFreeze
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
open R5WChart (grid)
variable {n : ℕ} {K : Type} [LinearOrder K] {u : Num V → Old V} {M : Thin.Model true (n+1) V}
  {A : Raw (Tests V)} (names : BareRun.Named M.toHeadData) (ad : Admissible M.toHeadData u)
  (k : Keys V K) (p : Ranking M.toHeadData)
  (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
  (F : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    R4Forest.Tails (Num V) (Old V))
  (adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    F.admissible = Admissible M.toHeadData)
variable {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)]
  {L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)}
  (W : R5WChart.Groups (selected R names ad k p h F adm) L) (prices : ∀ i, Prices (L i))

theorem first_pass (s : let S := bareSetup R names ad k p h F adm
    FirstInput S (execute M S).choose) :
    let S := bareSetup R names ad k p h F adm
    let g := (execute M S).choose
    Windows S g ∧ LimitCheck S g := by
  intro S g
  have u : Later S g := vacant_later g
  have w : Windows S g := by
    apply windows (execute M S).choose_spec.1 s
    intro t a ne many small
    obtain ⟨z,r,c,d⟩ := u t a ne many small
    exact ⟨z,r,c,.inl d⟩
  exact ⟨w,bare_of_windows R names ad k p h F adm w⟩

theorem joint (words : Safe.Thresholds W)
    (s : let S := bareSetup R names ad k p h F adm
      FirstInput S (execute M S).choose)
    (later : let S := setup R names ad k p h F adm W prices
      PaidInput S (execute M S).choose) :
    let S := setup R names ad k p h F adm W prices
    let g := (execute M S).choose
    Windows S g ∧ LimitCheck S g := by
  intro S g
  let B := bareSetup R names ad k p h F adm
  have c : R5WChart.Common B S := R5WChart.shared W prices (slots R names) (sheet R names ad k p)
    (data R names ad ((rows R names).bare (grid M)) k (rank R names p))
    (data R names ad (W.scan (grid M) prices) k (rank R names p)) (rank R names p) names h F adm
  have run := (execute M S).choose_spec.1
  have t := (common c (execute M B).choose_spec.1 run).mp s
  have w := windows run t later
  exact ⟨w,full_of_windows R names ad k p h F adm W prices words w⟩
end
end R5WSample
