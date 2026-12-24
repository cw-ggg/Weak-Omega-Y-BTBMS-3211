import R5WArrivalsCuts
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WArrivals
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WFreeze R5WInternal R5WBranches R5WPool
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

local notation "S₀" => bareSetup R names ad k p h F adm
local notation "scan₀" => R5WChart.Rows.bare (grid M) (rows R names)
local notation "g₀" => Classical.choose (execute M S₀)

variable (priority : OnSquares M (fun x y => (rank R names p).rank x ≤ (rank R names p).rank y))
  (keys : Safe.LocalKey M.toHeadData k)
include priority keys

theorem bare_inputs (t : R5WChart.Event (R5WChart.vacant M.toHeadData n)) : Inputs M S₀ t := by
  refine inputs R (c := (scan₀).cut t) (names' := names) (ad := ad) (p := p) rfl rfl keys priority ?_
  apply Safe.locate
  have time := Safe.bare_time (grid M) t
  have v := time.comp (Δ := up {old (V := V)} nat) Prod.snd
    (by rintro _ rfl;exact Bare.Endpoint.Local.Term.snd _ _ _)
  exact ((Safe.below (Safe.clear_read R names)).and v).congr fun _ => ((scan₀).slot _ _ _).symm

theorem bare (i) (hi : R5WChart.Longer M.toHeadData i) :
    R5WLimits.PairAt S₀ g₀ (R5WChart.empty _ i hi false) (R5WChart.empty _ i hi true) := by
  have m : Matches R names ad scan₀ k S₀ := ⟨rfl,rfl,rfl⟩
  exact emptyAt (execute M S₀).choose_spec.1 (frozen m _) (.ofDef (Safe.stock R names ad))
    (fun t _ => bare_inputs R names ad k p h F adm priority keys t) i hi

theorem before (e : R5WChart.Event (R5WChart.vacant M.toHeadData n))
    (l : e < R5WChart.middle _) : SeenAt S₀ g₀ e := by
  have m : Matches R names ad scan₀ k S₀ := ⟨rfl,rfl,rfl⟩
  exact beforeMiddle (execute M S₀).choose_spec.1 (frozen m _) (.ofDef (Safe.stock R names ad))
    (fun t _ => bare_inputs R names ad k p h F adm priority keys t) e l

theorem middle (lim : LimitAt S₀ g₀ (R5WChart.middle _)) : SeenAt S₀ g₀ (R5WChart.middle _) := by
  have m : Matches R names ad scan₀ k S₀ := ⟨rfl,rfl,rfl⟩
  refine through (execute M S₀).choose_spec.1 (R5WChart.stamped _ _) (frozen m _)
    (.ofDef (Safe.stock R names ad)) _ (fun t _ => bare_inputs R names ad k p h F adm priority keys t) ?_
  intro t l
  rcases l.eq_or_lt with rfl|a
  · exact lim
  intro ne many _
  rcases R5WChart.limit_cases h t ne many with rfl|⟨x,_⟩|rfl
  · exact a.false.elim
  · exact x.elim
  exact (a.not_ge (R5WChart.top _ _)).elim

theorem need (lim : LimitAt S₀ g₀ (R5WChart.middle _)) : Need R names ad k p h F adm := by
  intro b
  obtain ⟨c,r⟩ := middle R names ad k p h F adm priority keys lim b
  exact ⟨c,fun x m _ _ => r x m⟩

variable {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)]
  {L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)}
  (W : R5WChart.Groups (selected R names ad k p h F adm) L) (prices : ∀ i, Prices (L i))

local notation "S₁" => R5WFreeze.setup R names ad k p h F adm W prices
local notation "g₁" => Classical.choose (execute M S₁)

theorem early (i) (hi : R5WChart.Longer M.toHeadData i) :
    R5WLimits.PairAt S₁ g₁ (R5WChart.empty _ i hi false) (R5WChart.empty _ i hi true) := by
  have m := R5WFreeze.same R names ad k p h F adm W prices
  refine emptyAt (execute M S₁).choose_spec.1 (frozen m _) (.ofDef (Safe.stock R names ad)) ?_ i hi
  intro t l
  exact inputs R (c := (W.scan (grid M) prices).cut t) (names' := names) (ad := ad) (p := p) rfl rfl
    keys priority (Safe.early W (grid M) prices (Safe.clear_read R names) l.le)
end
end R5WArrivals
