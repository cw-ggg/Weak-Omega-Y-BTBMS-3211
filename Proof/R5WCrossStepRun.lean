import R5WCrossStepLocal
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WCrossStep
open R5WFreeze (Keys slots rows init label Physical)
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
    fun x => k.value x (i x),p.size⟩

def selected := R5WChart.selected (rows R names) (slots R names) (sheet R names ad k p)
  (data R names ad ((rows R names).bare (grid M)) k p)
  p names h F adm

variable {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)]
  {L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)}
  (W : R5WChart.Groups (selected R names ad k p h F adm) L) (prices : ∀ i, Prices (L i))

def setup := R5WChart.setup _ (slots R names) _
  (data R names ad (W.scan (grid M) prices) k p) p names h F adm

theorem same : Matches R names ad (W.scan (grid M) prices) k (setup R names ad k p h F adm W prices) :=
  ⟨rfl,rfl,rfl⟩

theorem first : Physical R (W.scan (grid M) prices) where
  first x _ _ l _ a := (W.first_cut (grid M) prices x).trans (init R names l a)

theorem select_iff (x : Old V) (i : Num V) :
    let S := setup R names ad k p h F adm W prices
    (selected R names ad k p h F adm).active x i ↔
      S.picked (view V (execute M S).choose) (R5WChart.middle _) x ∧ (rows R names).active x i :=
  R5WChart.selected_iff (rows R names) (slots R names) (sheet R names ad k p)
    (data R names ad ((rows R names).bare (grid M)) k p)
    p names h F adm W prices (data R names ad (W.scan (grid M) prices) k p) x i

def bareSetup := R5WChart.setup _ (slots R names) _
  (data R names ad ((rows R names).bare (grid M)) k p) p names h F adm

theorem preliminary (priority : OnSquares M (fun x y => p.rank x ≤ p.rank y))
    (keys : R5WFreeze.Safe.LocalKey M.toHeadData k) : R5WLimits.Physical M (bareSetup R names ad k p h F adm) := by
  let B := (rows R names).bare (grid M)
  have m : Matches R names ad B k (bareSetup R names ad k p h F adm) := ⟨rfl,rfl,rfl⟩
  refine Safe.physical R m priority keys ?_
  intro e
  apply R5WFreeze.Safe.locate
  have u := R5WFreeze.Safe.bare_time (grid M) e
  have v := u.comp (Δ := up {old (V := V)} nat) Prod.snd
    (by rintro _ rfl;exact Bare.Endpoint.Local.Term.snd _ _ _)
  exact ((R5WFreeze.Safe.below (R5WFreeze.Safe.clear_read R names)).and v).congr fun _ => (B.slot _ _ _).symm


local notation "S₀" => bareSetup R names ad k p h F adm
local notation "g₀" => Classical.choose (execute M S₀)
local notation "Y₀" => selected R names ad k p h F adm
local notation "picked₀" => Setup.picked S₀ (view V g₀) (Setup.first S₀)

theorem bareMatch : Matches R names ad ((rows R names).bare (grid M)) k (S₀) := ⟨rfl,rfl,rfl⟩

theorem optimal (priority : OnSquares M (fun x y => p.rank x ≤ p.rank y))
    (keys : R5WFreeze.Safe.LocalKey M.toHeadData k) :
    let S := S₀
    let g := g₀
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ x, S.picked (view V g) S.first x → (S.raw S.first).selected F x := by
  exact R5WGoodPart.optimal (S₀) (execute M (S₀)).choose_spec.1
    (preliminary R names ad k p h F adm priority keys) p.sizeFirst

open R5WChart (by_row trim_iff)
theorem sender (z : (Y₀).Occ) : picked₀ z.val.1 := by
  have pick := ((trim_iff (rows R names) S₀ g₀ _ _).mp z.property).1
  have run := (execute M S₀).choose_spec.1
  have l : (S₀).first < R5WChart.middle _ := by_row _ (by simp [bareSetup,R5WChart.setup,R5WChart.row,R5WChart.middle,R5WChart.first,R5WChart.single,R5WChart.site])
  let S := S₀
  have mem : ((S₀).actual (view V g₀) (R5WChart.middle _)).member z.val.1 := by
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    obtain ⟨d,q,r⟩ := S.picked_bad run pick
    exact r ▸ (q.2.1 ⊥).1
  exact ((S₀).inter run _ ⟨⟨_,l⟩⟩ _).mp mem _ l

end
end R5WCrossStep
