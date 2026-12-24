import R5WFreezeAudit
import R5WFreezeBare
import R5WPricesGroups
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

variable {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)]
  {L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)}
  (W : R5WChart.Groups (selected R names ad k p h F adm) L) (prices : ∀ i, Prices (L i))

/-- Prices are attached only to records selected in the preliminary run. -/
def actualStage := stage (M := M) R k names ad (W.scan (grid M) prices) (rank R names p)

theorem actual_laws {J B : Type} [LinearOrder J] [LinearOrder B] (Z : Table (Old V) Unit J B) :
    (actualStage R names ad k p h F adm W prices).Laws names h Z F adm ↔
      let S := setup R names ad k p h F adm W prices
      Nonempty (R5WModelReview.Fields (M := M) S (execute M S).choose (R5WChart.last _) Z) :=
  R5WChart.laws_iff _ _ _ _ _ _ _ _ _ _

theorem registered :
    let S := setup R names ad k p h F adm W prices
    let g := (execute M S).choose
    S.run g ∧ Clean V S.grid.d g ∧ S.Frozen (view V g) ∧
      (∀ j, S.run j → Clean V S.grid.d j → j = g) ∧
      (∀ x, S.picked (view V g) (R5WChart.last _) x → (S.raw (R5WChart.last _)).name x = ⊥) ∧
      Nonempty (Cursors M.toHeadData (S.actual (view V g))) := by
  intro S g
  obtain ⟨r,c,_⟩ := (execute M S).choose_spec
  have eq := same R names ad k p h F adm W prices
  exact ⟨r,c,frozen eq _,fun j t l => R5WModelReview.run_unique t l r c,
    terminal R names ad k p h F adm W prices,⟨cursors eq _⟩⟩

theorem squares (priority : OnSquares M (fun x y =>
    (rank R names p).rank x ≤ (rank R names p).rank y)) (keys : Safe.LocalKey M.toHeadData k)
    (terms : Safe.Paid W) : R5WLimits.Physical M (setup R names ad k p h F adm W prices) :=
  Safe.physical R (same R names ad k p h F adm W prices) priority keys
    (Safe.cuts W (grid M) prices (Safe.clear_read R names) terms)

/-- A window of the preliminary selection at the middle cut suffices.
There is no need for a set containing all selected records at once. -/
theorem squares_on (priority : OnSquares M (fun x y =>
    (rank R names p).rank x ≤ (rank R names p).rank y)) (keys : Safe.LocalKey M.toHeadData k)
    (words : Safe.Thresholds W)
    (chosen : let S := setup R names ad k p h F adm W prices
      ∀ b, Window b (S.picked (view V (execute M S).choose) (R5WChart.middle _))) :
    R5WLimits.Physical M (setup R names ad k p h F adm W prices) :=
  Safe.physical_on R (same R names ad k p h F adm W prices) priority keys
    (local_cuts R names ad k p h F adm W prices (middle_window R names ad k p h F adm W prices chosen) words)

variable {m : ℕ} {D : R5WCode.Decoder m} {d : Num V → Num V}

/-- Only actual zero tickets need to match the mixed comparison. -/
def Agrees (H : HeadData V) (D : R5WCode.Decoder m) (u : Num V → Old V) (f : Old V → K) :=
  ∀ x y, Ticket R H u (numeral H x) → Ticket R H u (numeral H y) →
    R5WMixed.Before R D (loc R x) (loc R y) → f (numeral H x) < f (numeral H y)

theorem begin_at (s : Source R D d) (pool : ∀ i, R5WBlocks.member M.toHeadData R d (u i))
    (v : Seed R M.toHeadData D u)
    (fit : let S := setup R names ad k p h F adm W prices
      Agrees R M.toHeadData D u (S.raw S.first).key) :
    let S := setup R names ad k p h F adm W prices
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∃ y, (S.raw S.first).candidate F ↑(zero M.toHeadData) y := by
  intro S
  obtain ⟨y,ok,t,lt⟩ := v
  have q := zero_iff (same R names ad k p h F adm W prices)
    (first R names ad k p h F adm W prices) s pool
  have step (i j) (l : smallLt M.toHeadData i j) : (S.raw S.first).key (y j) < (S.raw S.first).key (y i) := by
    obtain ⟨a,b,ea,eb,f⟩ := lt i j l
    rw [ea,eb]
    exact fit a b (ea ▸ t j) (eb ▸ t i) f
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  exact ⟨y,by rw [adm];exact ok,fun i => (q _).mpr (t i),fun {i j} l => step i j l⟩

/-- Choose the full keys and the tie-breaking code before preselection. -/
theorem prepare (M : Thin.Model true (n+1) V) (names : BareRun.Named M.toHeadData) :
    ∃ (A B K : Type) (_ : LinearOrder A) (_ : LinearOrder B) (_ : LinearOrder K)
      (d : R5WKeys.TextOrder R M.toHeadData A) (P : R5WKeys.Parts M.toHeadData A B)
      (k : Keys V K) (p : Ranking M.toHeadData),
      R5WKeys.Complete R d P ∧ R5WKeys.Reads R P k ∧ Safe.LocalKey M.toHeadData k ∧
      OnSquares M (fun x y => (rank R names p).rank x ≤ (rank R names p).rank y) := by
  obtain ⟨A,B,K,l,b,o,d,P,k,v,r,t⟩ := R5WKeys.full R names
  obtain ⟨p,c⟩ := Safe.priority R M names
  exact ⟨A,B,K,l,b,o,d,P,k,p,v,r,t,c⟩

variable {A₁ B C : Type} [LinearOrder A₁] [LinearOrder B] [LinearOrder C]
  {P : R5WKeys.Parts M.toHeadData A₁ B} {alpha : R5WPrices.Alphabet A₁ C}
  {decoder : R5WCode.Decoder n} {a : R5WPrices.Audit R decoder P alpha (selected R names ad k p h F adm)}

theorem from_preliminary (c : R5WPrices.Archive a L)
    (priority : OnSquares M (fun x y => (rank R names p).rank x ≤ (rank R names p).rank y))
    (keys : R5WKeys.Reads R P k) (chosen : Need R names ad k p h F adm) :
    R5WLimits.Physical M (setup R names ad k p h F adm c.groups prices) :=
  Safe.physical_on R (same R names ad k p h F adm c.groups prices) priority (R5WKeys.localKey names keys)
    (local_cuts R names ad k p h F adm c.groups prices chosen
      (Safe.thresholds R decoder names P c.paid (fun _ => rfl)))

theorem archive_squares (c : R5WPrices.Archive a L)
    (priority : OnSquares M (fun x y => (rank R names p).rank x ≤ (rank R names p).rank y))
    (keys : R5WKeys.Reads R P k)
    (chosen : let S := setup R names ad k p h F adm c.groups prices
      ∀ b, Window b (S.picked (view V (execute M S).choose) (R5WChart.middle _))) :
    R5WLimits.Physical M (setup R names ad k p h F adm c.groups prices) :=
  squares_on R names ad k p h F adm c.groups prices priority (R5WKeys.localKey names keys)
    (Safe.thresholds R decoder names P c.paid (fun _ => rfl)) chosen
end
end R5WFreeze
