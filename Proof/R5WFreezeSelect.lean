import R5WFreezeZero
import R5WChartSelect
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WFreeze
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

def sheet (i : Old V → Num V) : Fibre M.toHeadData K (O M.toHeadData) :=
  ⟨(origin R names ad).stock,fun x => label R M.toHeadData x (i x),
    fun x => k.value x (i x),(rank R names p).size⟩

def selected := R5WChart.selected (rows R names) (slots R names) (sheet R names ad k p)
  (data R names ad ((rows R names).bare (grid M)) k (rank R names p))
  (rank R names p) names h F adm

variable {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)]
  {L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)}
  (W : R5WChart.Groups (selected R names ad k p h F adm) L) (prices : ∀ i, Prices (L i))

def setup := R5WChart.setup _ (slots R names) _
  (data R names ad (W.scan (grid M) prices) k (rank R names p)) (rank R names p) names h F adm

theorem same : Matches R names ad (W.scan (grid M) prices) k (setup R names ad k p h F adm W prices) :=
  ⟨rfl,rfl,rfl⟩

theorem first : Physical R (W.scan (grid M) prices) where
  first x _ _ l _ a := (W.first_cut (grid M) prices x).trans (init R names l a)

theorem select_iff (x : Old V) (i : Num V) :
    let S := setup R names ad k p h F adm W prices
    (selected R names ad k p h F adm).active x i ↔
      S.picked (view V (execute M S).choose) (R5WChart.middle _) x ∧ (rows R names).active x i :=
  R5WChart.selected_iff (rows R names) (slots R names) (sheet R names ad k p)
    (data R names ad ((rows R names).bare (grid M)) k (rank R names p))
    (rank R names p) names h F adm W prices (data R names ad (W.scan (grid M) prices) k (rank R names p)) x i

theorem terminal :
    let S := setup R names ad k p h F adm W prices
    ∀ x, S.picked (view V (execute M S).choose) (R5WChart.last _) x →
      (S.raw (R5WChart.last _)).name x = ⊥ := by
  intro S x l
  have live : (S.actual (view V (execute M S).choose) (R5WChart.last _)).member x := by
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) S.h
    obtain ⟨y,c,rfl⟩ := S.picked_bad (execute M S).choose_spec.1 l
    exact (c.2.1 ⊥).1
  apply spent (same R names ad k p h F adm W prices)
  intro z g load
  have eq := R5WChart.terminal_cut (rows R names) (slots R names) (sheet R names ad k p)
    (data R names ad ((rows R names).bare (grid M)) k (rank R names p))
    (rank R names p) names h F adm W prices (data R names ad (W.scan (grid M) prices) k (rank R names p)) live
  exact eq.trans (congrArg (fun y => len R (head R y)) (address_eq R load))
end
end R5WFreeze
