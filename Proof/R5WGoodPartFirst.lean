import R5WGoodPartRun
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace R5WGoodPart
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open BoundedDef HullTriangle R4Forest R5WInternal R5WFreeze R5WChanges R5WChart Classical
open R5WLogic HeadClock R5WRegister R5WDescent R5WPrices R5WChoose R5WArrivals
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A B C K L : Type} {V : ℕ → U → U → Prop}
  {n : Nat} {M : Thin.Model true (n+1) V} {Q : Raw (Tests V)}
  [LinearOrder K] [LinearOrder L] [LinearOrder A] [LinearOrder B] [LinearOrder C]
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
variable {u : Num V → Old V} (names : BareRun.Named M.toHeadData) (ad : Admissible M.toHeadData u)
  (k : Keys V K) (p : Ranking M.toHeadData)
  (h : letI := numOrder M.toHeadData; KeyDecode.Numbers Q)
  (J₀ : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    R4Forest.Tails (Num V) (Old V))
  (adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    J₀.admissible = Admissible M.toHeadData)

local notation "S₀" => bareSetup R names ad k p h J₀ adm
local notation "g₀" => Classical.choose (execute M S₀)
local notation "Y₀" => R5WFreeze.selected R names ad k p h J₀ adm
local notation "Z₀" => Setup.raw S₀ (Setup.first S₀)
local notation "picked₀" => Setup.picked S₀ (view V g₀) (Setup.first S₀)

variable {D : R5WCode.Decoder n} {P : R5WKeys.Parts M.toHeadData A B}
  {F : Alphabet A C} {f : Num V → Num V} {key : Old V → L} {cost : Ranking M.toHeadData}

theorem picked_def : Def V {old} picked₀ :=
  (S₀).picked_def (known_view (Term.const g₀)) (e := fun _ => (S₀).first) (x := id)
    (Term.const _) (.inl rfl)

/-- Auxiliary support only. It does not change the paid scan. -/
def firstRows : Rows M.toHeadData where
  len x := if picked₀ x then (rows R names).len x else (rows R names).clear x
  clear := (rows R names).clear
  le x := by
    have t := (rows R names).le x
    letI := numOrder M.toHeadData
    split
    · exact t
    exact le_rfl
  lengths := by
    have b := (picked_def R names ad k p h J₀ adm).fst (nat (V := V))
    apply ((b.and (rows R names).lengths).or (b.neg.and (rows R names).counts)).congr
    intro z
    dsimp only
    split <;> tauto
  counts := (rows R names).counts

local notation "Y₁" => firstRows R names ad k p h J₀ adm

theorem first_iff (r : Old V) (i : Num V) :
    (Y₁).active r i ↔ picked₀ r ∧ (rows R names).active r i := by
  dsimp only [Rows.active,firstRows]
  letI := numOrder M.toHeadData
  split
  · tauto
  rename_i q
  exact ⟨fun v => (v.1.not_gt v.2).elim,fun v => (q v.1).elim⟩

theorem first_test (read : R5WKeys.Reads R P k)
    (prio : OnSquares M (fun x y => (R5WFreeze.rank R names p).rank x ≤ (R5WFreeze.rank R names p).rank y)) :
    ActiveTest Y₁ := by
  have l : (S₀).first < R5WChart.middle _ := by_row _ (by
    simp [bareSetup,R5WChart.setup,R5WChart.row,R5WChart.middle,R5WChart.first,R5WChart.single,site])
  have q := R5WArrivals.before R names ad k p h J₀ adm prio (R5WKeys.localKey names read) _ l
  have z := Test.unary (H := M.toHeadData) (picked_def R names ad k p h J₀ adm) q
  exact ((z.fst nat).and (.ofDef (Safe.active R names))).congr fun _ => (first_iff R names ad k p h J₀ adm _ _).symm

def widen (x : (Y₀).Occ) : (Y₁).Occ :=
  ⟨x.val,(first_iff R names ad k p h J₀ adm _ _).mpr ⟨sender R names ad k p h J₀ adm x,
    ((trim_iff (rows R names) S₀ g₀ _ _).mp x.property).2⟩⟩

theorem restrict (a : R5WPrices.Audit R D P F Y₁) (v : R5WPrices.Audit R D P F Y₀)
    (b : Letters P F) (price : Priced a b) : Priced v b := by
  obtain ⟨G,o,L,W,e,t⟩ := price
  exact ⟨G,o,L,⟨W.letters,W.book,fun i x => W.cover i (widen R names ad k p h J₀ adm x)⟩,e,t⟩

variable {T : R5KProgram.BitTest (R5WInternal.good n)}
  (src : R5WBranches.Source R D f) (pool : ∀ i, R5WBlocks.member M.toHeadData R f (u i))
  (cert : Certified D T) (test : ∀ i, R5WKeys.Profile R (f i))
  {d : R5WKeys.TextOrder R M.toHeadData A} (s : Sound R D) (c : R5WKeys.Checked R D)
  (ok : R5WKeys.Complete R d P) (t : Trim d (pureZero s names) C)

include src pool cert test s c ok t in
theorem first_audit : R5WPrices.Audit R D P t.alpha Y₁ := by
  refine audited s names t c ok ?_ ?_ rfl
  · intro x
    have run := (execute M S₀).choose_spec.1
    have m := (first_iff R names ad k p h J₀ adm _ _).mp x.property
    exact R5WKeys.old_price (R5WKeys.bareMatch R names ad k p h J₀ adm) (R5WKeys.barePhysical R names)
      run src pool cert test (R5WChanges.present run m.1)
  intro x
  exact (R5WKeys.num_order names _ _ R.less).mp ((first_iff R names ad k p h J₀ adm _ _).mp x.property).2.2

local notation "firstAudit" => first_audit R names ad k p h J₀ adm src pool cert test s c ok t
local notation "realAudit" => selectedAudit s c ok t (R5WKeys.selectedPhysical R names ad k p h J₀ adm src pool cert test)

theorem first_prices (read : R5WKeys.Reads R P k)
    (prio : OnSquares M (fun x y => (R5WFreeze.rank R names p).rank x ≤ (R5WFreeze.rank R names p).rank y))
    (best : let T' := R5WBlocks.pool R f M.toHeadData key cost
      letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
      Best T' J₀ cost.rank () u)
    (b : Letters P t.alpha)
    (blocks : LocalBlocks R names ad k p h J₀ adm firstAudit b f key cost) : Priced realAudit b :=
  restrict R names ad k p h J₀ adm firstAudit realAudit b
    (run_on R names ad k p h J₀ adm _ _ read prio (first_test R names ad k p h J₀ adm read prio) best blocks)
end
end R5WGoodPart
