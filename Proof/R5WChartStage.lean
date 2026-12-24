import R5WChartGrid
import R5WModelReviewRun

/-! Re-encoding the events of this chart in Stage.Laws preserves the actual
preparation code, the five-row address and the entire setup. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WChart
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WRegister R5WDescent R5WChoose R5WModelReview R4Forest
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
noncomputable section
variable {U X K S L J : Type} {V : ℕ → U → U → Prop} {n : ℕ}
  {M : Thin.Model true (n+1) V} {A : Raw (Tests V)} [LinearOrder K]

def grid (M : Thin.Model true (n+1) V) : Five M.toHeadData (n+2) :=
  (PacketTower.all M (num M.toHeadData 4)).choose

variable (P : Source M.toHeadData n X) (slots : Slots M.toHeadData)
  (raw : Event P → Fibre M.toHeadData K S) (w : TableData (events P (grid M)) raw)
  (p : Ranking M.toHeadData)

def stage : Stage M (Event P) K S :=
  ⟨events P (grid M),chart P (grid M),first P,last P,bottom P,top P,slots,raw,w,p⟩

variable (names : BareRun.Named M.toHeadData)
  (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
  (D : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    Tails (Num V) (Old V))
  (adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    D.admissible = Admissible M.toHeadData)

def setup : Setup (events P (grid M)) M.toHeadData n K S :=
  ⟨grid M,chart P (grid M),first P,bottom P,slots,raw,w,p,names,A,h,D,adm⟩

variable [LinearOrder S] [LinearOrder L] [LinearOrder J]

theorem laws_iff (Z : Table (Old V) Unit L J) :
    (stage P slots raw w p).Laws names h Z D adm ↔
      let R := setup P slots raw w p names h D adm
      Nonempty (Fields (M := M) R (execute M R).choose (last P) Z) := by
  have same (B : Events V (Event P)) (u : TableData B raw) (F : Chart B M.toHeadData n)
      (a : B.code = (events P (grid M)).code) (b : F.site = (chart P (grid M)).site) :
      (let R : Setup B M.toHeadData n K S :=
        ⟨grid M,F,first P,bottom P,slots,raw,u,p,names,A,h,D,adm⟩
       Nonempty (Fields (M := M) R (execute M R).choose (last P) Z)) ↔
      let R := setup P slots raw w p names h D adm
      Nonempty (Fields (M := M) R (execute M R).choose (last P) Z) := by
    have eq : B = events P (grid M) := by
      have bd := Check.ext M.toHeadData B.bound (events P (grid M)).bound fun z => by
        rw [B.cover,(events P (grid M)).cover,a]
      cases B
      exact Events.mk.injEq .. |>.mpr ⟨a,bd⟩
    subst B
    have eq : F = chart P (grid M) := by
      cases F
      exact R5WRegister.Chart.mk.injEq .. |>.mpr b
    subst F
    rfl
  let c := (chart P (grid M)).recode (grid M) w
  exact same c.choose c.choose_spec.2.2.1 c.choose_spec.2.2.2.choose
    c.choose_spec.2.1 c.choose_spec.2.2.2.choose_spec

/- The first selected pool can be computed before P, on the singleton chart.
The two runs use the very same packet witness, arithmetic and tails. -/
omit [LinearOrder S] in
theorem same_bottom (u : TableData (R5WRegister.single M.toHeadData) (fun _ => raw (first P))) :
    let H := M.toHeadData
    let B : Setup (R5WRegister.single H) H n K S := ⟨grid M,singleChart H n,(),fun _ => le_rfl,
      slots,fun _ => raw (first P),u,p,names,A,h,D,adm⟩
    let R := setup P slots raw w p names h D adm
    let W := R5WLogic.view V (execute M R).choose
    let Y := R5WLogic.view V (execute M B).choose
    (∀ a, R.kept W a (first P) ↔ B.kept Y a ()) ∧
    R.picked W (first P) = B.picked Y () ∧ R.actual W (first P) = B.actual Y () := by
  intros H B R W Y
  exact R.sameBottom B (execute M R).choose_spec.1 (execute M B).choose_spec.1 rfl rfl rfl rfl

end
end R5WChart
