import R5WJoinBook
import R5WArrivals

/-! 原扫描负责相邻切及身体，全长查询负责构造最终阶段。 -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5WJoin
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WHistory R5KProgram R5WFreeze R5WModelReview
open R5WChart (grid last)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A C B K I : Type} {V : ℕ → U → U → Prop}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {n : ℕ} {D : Decoder n} {E : BitTest (good n)} {Q : Extra n}
  [LinearOrder A] [LinearOrder C] [LinearOrder B] [LinearOrder K] [LinearOrder I]
  {u : Num V → Old V} {M : Thin.Model true (n+1) V}
  {names : BareRun.Named M.toHeadData} {ad : Admissible M.toHeadData u}
  {k : Keys V (WithBot K)} {p : Ranking M.toHeadData}
  {A₀ : Raw (Tests V)} {h : letI := numOrder M.toHeadData; KeyDecode.Numbers A₀}
  {F : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    Tails (Num V) (Old V)}
  {adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    F.admissible = Admissible M.toHeadData}
  {P : R5WKeys.Parts M.toHeadData A B} {alpha : R5WPrices.Alphabet A C}
  {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)] {L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)}
  {a : R5WPrices.Audit R D P alpha (selected R names ad k p h F adm)}
  (c : R5WPrices.Archive a L) (price : ∀ i, R5WLogic.Prices (L i))

local notation "S₀" => setup R names ad k p h F adm c.groups price
local notation "g₀" => Classical.choose (execute M S₀)
local notation "scan₀" => c.groups.scan (grid M) price
local notation "H₀" => M.toHeadData

/-- 修剪只发生在落选行。末切保留签发的每个母项都在末表中。 -/
theorem finish (b : O H₀) (q : Old V) (keep : (S₀).kept (view V g₀) b (last _))
    (issue : Issued H₀ b q) (x : Old V) (m : Mother H₀ q x) :
    (scan₀).cut (last _) x = R5WKeys.lengthAt R H₀ x := by
  have run := (execute M S₀).choose_spec.1
  have mem := R5WChanges.present run (R5WChanges.enrolled run keep ⟨q,issue,m⟩).1
  exact R5WChart.terminal_cut (rows R names) (slots R names) (sheet R names ad k p)
    (data R names ad ((rows R names).bare (grid M)) k (rank R names p))
    (rank R names p) names h F adm c.groups price (S₀).data mem

variable {d t : Num V → Num V} {ord : R5WKeys.TextOrder R M.toHeadData A}
  {key : Old V → I} {r : Ranking M.toHeadData}
local notation "Z₀" => R5WBlocks.pool R d H₀ key r

theorem stop (cert : Certified D E) (history : Book R H₀ D (checks D Q) d t)
    (old : Admissible H₀ (OldInduction.old H₀ ∘ d)) (mark : ∀ j, Marked R D (d j))
    (fall : ∀ i j, i < j → Earlier R (d j) (d i))
    (pool : ∀ i, R5WBlocks.member H₀ R d (u i)) (seed : Seed R H₀ D u)
    (cmp : R5WPool.Compares H₀ R D d key) (cost : R5WPool.Priced H₀ R r)
    (best : let Z := Z₀; letI := numOrder H₀; letI := numBot (H := H₀) h
      Best Z F r.rank () u)
    (s : R5WRender.Scale R ord K) (value : ∀ x i, k.value x i = ↑(s.value (x,.cut i)))
    (top : R5WKeys.Complete R ord P) (read : R5WKeys.Reads R P k)
    (bare : alpha.cap 0 = R5WKeys.bare R ord)
    (priority : OnSquares M (fun x y => (rank R names p).rank x ≤ (rank R names p).rank y))
    (windows : R5WSample.Windows S₀ g₀) : False := by
  have mat := R5WFreeze.same R names ad k p h F adm c.groups price
  have ph := R5WFreeze.first R names ad k p h F adm c.groups price
  have run := (execute M S₀).choose_spec.1
  obtain ⟨src,tapes,laws,sound,seen,shifts,test,_⟩ := R5WTapes.checked names history old fall mark
  have runs := R5WTapes.runs mat ph run src pool laws sound seen shifts test s value
  have cand := R5WKeys.candidate (checked names history old fall).1 top read mat ph src pool seed
  obtain ⟨_,change,send⟩ := R5WRender.actual c price cert s value top bare history old mark fall pool
  have res := R5WArrivals.result R names ad k p h F adm c price priority read windows
  have cut := Safe.early c.groups (grid M) price (Safe.clear_read R names) (R5WChart.bottom _ _)
  have body := R5WTerminal.fields_body (p' := p) (e := last _) mat ph run cert (R5WTapes.terminal history)
    old fall mark pool cmp cost rfl res.traces best (R5WKeys.localKey names read) cut top read
    (fun b q z y x w => (finish c price b q z y x w).ge) runs tapes
  have rem : R5WSelection.Remaining S₀ g₀ (last _) Z₀ :=
    ⟨fun u e l b _ => change u e l b,fun b _ u e l => change u e l ↑b,send,body⟩
  have tests := R5WArrivals.checks R names ad k p h F adm c price priority read windows
  have res' := R5WSelection.result R names ad k p h F adm c price priority read
    tests.bare tests.word tests.limit
  have laws := R5WSelection.stage_laws R names ad k p h F adm c price res' rem
  rw [R5WSelection.first R names ad k p h F adm c price] at cand
  exact (R5WSelection.stage R names ad k p h F adm c price).stop names h Z₀ F adm laws cand
end
end R5WJoin
