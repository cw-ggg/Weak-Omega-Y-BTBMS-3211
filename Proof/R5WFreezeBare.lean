import R5WFreezePrices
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


def bareSetup := R5WChart.setup _ (slots R names) _
  (data R names ad ((rows R names).bare (grid M)) k (rank R names p)) (rank R names p) names h F adm

theorem preliminary (priority : OnSquares M (fun x y => (rank R names p).rank x ≤ (rank R names p).rank y))
    (keys : Safe.LocalKey M.toHeadData k) : R5WLimits.Physical M (bareSetup R names ad k p h F adm) := by
  let B := (rows R names).bare (grid M)
  have m : Matches R names ad B k (bareSetup R names ad k p h F adm) := ⟨rfl,rfl,rfl⟩
  refine Safe.physical R m priority keys ?_
  intro e
  apply Safe.locate
  have u := Safe.bare_time (grid M) e
  have v := u.comp (Δ := up {old (V := V)} nat) Prod.snd
    (by rintro _ rfl;exact Bare.Endpoint.Local.Term.snd _ _ _)
  exact ((Safe.below (Safe.clear_read R names)).and v).congr fun _ => (B.slot _ _ _).symm

/-- Selection bits are only relevant to rows with a remaining positive
slot. No information is needed for empty or fully bare rows. -/
def Need :=
  let S := bareSetup R names ad k p h F adm
  ∀ b : Old V, ∃ c : Old V, ∀ x, Mem (part V) x b → ∀ i, (rows R names).active x i →
    (Mem (part V) x c ↔ S.picked (view V (execute M S).choose) (R5WChart.middle _) x)

variable {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)]
  {L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)}
  (W : R5WChart.Groups (selected R names ad k p h F adm) L) (prices : ∀ i, Prices (L i))

theorem middle_window (chosen : let S := setup R names ad k p h F adm W prices
      ∀ b, Window b (S.picked (view V (execute M S).choose) (R5WChart.middle _))) :
    Need R names ad k p h F adm := by
  let S := bareSetup R names ad k p h F adm
  intro b
  obtain ⟨c,s⟩ := chosen b
  refine ⟨c,fun x m i active => (s x m).trans ?_⟩
  have eq := (select_iff R names ad k p h F adm W prices x i).symm.trans
    (R5WChart.trim_iff (rows R names) S (execute M S).choose x i)
  exact (and_iff_left active).symm.trans (eq.trans (and_iff_left active))

theorem local_cuts (chosen : Need R names ad k p h F adm) (words : Safe.Thresholds W) :
    ∀ b e, Safe.ReadOn M.toHeadData b ((W.scan (grid M) prices).cut e) := by
  intro b e
  let S := bareSetup R names ad k p h F adm
  obtain ⟨c,hit⟩ := chosen b
  have g : Bare.Endpoint.Local.Def M.toHeadData {old} (fun x => Mem (part V) x c) :=
    Bare.Endpoint.Local.Def.mem (.inl rfl) (.const _ (.old c.property))
  refine Safe.scan_on W (grid M) prices (Safe.clear_read R names) words
    ((g.fst nat).and (Safe.active R names)) ?_ e
  intro x hx i
  refine Iff.trans ?_ (R5WChart.trim_iff (rows R names) S (execute M S).choose x i).symm
  exact and_congr_left (hit x hx i)
end
end R5WFreeze
