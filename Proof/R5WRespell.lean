import R5WRespellBody
import R5WFreezeCuts

/- 实际双遍选取，末切耗尽对留存母项逐项成立。 -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace R5WRespell
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
open R5WChart (grid)
open R5WFreeze R5WModelReview
variable {n : ℕ} {K : Type} [LinearOrder K] {u : Num V → Old V} {M : Thin.Model true (n+1) V}
  {A : Raw (Tests V)} (names : BareRun.Named M.toHeadData) (ad : Admissible M.toHeadData u)
  (k : Keys V (WithBot K)) (p : Ranking M.toHeadData)
  (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
  (F : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    R4Forest.Tails (Num V) (Old V))
  (adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    F.admissible = Admissible M.toHeadData)
  {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)]
  {L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)}
  (W : R5WChart.Groups (R5WFreeze.selected R names ad k p h F adm) L) (prices : ∀ i, R5WLogic.Prices (L i))
  {I J : Type} [LinearOrder I] [LinearOrder J]
  {m : Nat} {D : R5WCode.Decoder m} {d : Num V → Num V} {Q : R5WHistory.Extra m}

local notation "S" => R5WFreeze.setup R names ad k p h F adm W prices
local notation "B" => W.scan (grid M) prices
local notation "H₀" => M.toHeadData
variable {g : U} {E : R5KProgram.BitTest (good m)}
  {Y : Type} [LinearOrder Y] {key : Old V → Y} {cost : Ranking M.toHeadData}
  {ord : R5WKeys.TextOrder R M.toHeadData I} {parts : R5WKeys.Parts M.toHeadData I J}

theorem done (run : (S).run g) (a q) (keep : (S).kept (view V g) a (R5WChart.last _))
    (issue : Issued (H₀) a q) (x) (hx : Mother (H₀) q x) :
    R5WKeys.lengthAt R (H₀) x = (B).cut (R5WChart.last _) x := by
  have live := R5WChanges.present run (R5WChanges.enrolled run keep ⟨q,issue,hx⟩).1
  have both := R5WChart.shared W prices (slots R names) (sheet R names ad k p)
    (data R names ad ((rows R names).bare (grid M)) k (rank R names p))
    (data R names ad (B) k (rank R names p)) (rank R names p) names h F adm
  rw [R5WChart.Scan.finish]
  exact (R5WChart.full_after (rows R names) both (execute M (R5WChart.setup _ (slots R names) _
    (data R names ad ((rows R names).bare (grid M)) k (rank R names p)) (rank R names p) names h F adm)).choose_spec.1
    run (R5WChart.by_row _ (by simp [R5WChart.row,R5WChart.middle,R5WChart.last,R5WChart.single,R5WChart.site])) live).symm

theorem actual (run : (S).run g)
    (cert : Certified D E) (verify : R5WHistory.Verified D (checks D Q))
    (old : Admissible (H₀) (OldInduction.old (H₀) ∘ d))
    (fall : ∀ i j, i < j → Earlier R (d j) (d i)) (ok : ∀ i, Marked R D (d i))
    (cmp : Compares (H₀) R D d key) (price : Priced (H₀) R cost)
    (priority : OnSquares M (fun x y => (rank R names p).rank x ≤ (rank R names p).rank y))
    (best : let Z := R5WBlocks.pool R d (H₀) key cost
      letI := numOrder (H₀); letI := numBot (H := H₀) h
      Best Z F cost.rank () u)
    (complete : R5WKeys.Complete R ord parts) (scale : R5WRender.Scale R ord K)
    (value : ∀ x i, k.value x i = ↑(scale.value (x,.cut i))) :
    let Z := R5WBlocks.pool R d (H₀) key cost
    let S₀ := (S)
    letI := numOrder (H₀)
    letI := numBot (H := H₀) h
    let V₀ := view V g
    let T := S₀.actual V₀
    ∀ a q, S₀.kept V₀ a (R5WChart.last _) → Issued (H₀) a q →
      Nonempty (R5WRead.Body F (T S₀.first) (T (R5WChart.last _)) Z S₀.slots a (Mother (H₀) q)) := by
  obtain ⟨_,book⟩ := R5WHistory.histories R names cert verify old ok
  have cut := Safe.early W (grid M) prices (Safe.clear_read R names) (R5WChart.bottom _ _)
  exact fields_body (R5WFreeze.same R names ad k p h F adm W prices)
    (R5WFreeze.first R names ad k p h F adm W prices) run cert book old fall ok cmp price
    (p' := p) rfl priority best cut complete scale value
    (fun a q keep issue x hx => (done R names ad k p h F adm W prices run a q keep issue x hx).le)
end
end R5WRespell
