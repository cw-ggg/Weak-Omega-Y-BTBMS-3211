import R5WSampleMiddle
set_option autoImplicit false
set_option maxHeartbeats 2400000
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


theorem bare_of_windows (windows : let S := bareSetup R names ad k p h F adm
    Windows S (execute M S).choose) :
    let S := bareSetup R names ad k p h F adm
    LimitCheck S (execute M S).choose := by
  intro S t l ne many small a _
  refine .inl (fun b => ?_)
  have c : Bare.Endpoint.Local.Calc M.toHeadData {old}
      (((rows R names).bare (grid M)).cut t) := by
    apply Safe.locate
    have u := Safe.bare_time (grid M) t
    have v := u.comp (Δ := up {old (V := V)} nat) Prod.snd
      (by rintro _ rfl;exact Bare.Endpoint.Local.Term.snd _ _ _)
    exact ((Safe.below (Safe.clear_read R names)).and v).congr fun _ =>
      (((rows R names).bare (grid M)).slot _ _ _).symm
  exact by_name M.toHeadData b (windows t l ne many small b) (Safe.name R names c a)
    (fun _ _ _ => Iff.rfl)

/-- The bare clock has just one possible non-isolated limit. -/
theorem bare (s : let S := bareSetup R names ad k p h F adm
    BareSteps S (execute M S).choose) :
    let S := bareSetup R names ad k p h F adm
    let g := (execute M S).choose
    Windows S g ∧ LimitCheck S g := by
  intro S g
  have windows : Windows S g := all_members (execute M S).choose_spec.1 s (vacant_later g)
  exact ⟨windows,bare_of_windows R names ad k p h F adm windows⟩

variable {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)]
  {L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)}
  (W : R5WChart.Groups (selected R names ad k p h F adm) L) (prices : ∀ i, Prices (L i))

/-- At a later cut only current survivors need a name. Their active slots
are exactly the untrimmed physical ones. -/
theorem full_of_windows (words : Safe.Thresholds W)
    (windows : let S := setup R names ad k p h F adm W prices
      Windows S (execute M S).choose) :
    let S := setup R names ad k p h F adm W prices
    LimitCheck S (execute M S).choose := by
  intro S t l ne many small a _
  let H := M.toHeadData
  let g := (execute M S).choose
  let B := W.scan (grid M) prices
  let Q := (S.actual (view V g) t).member
  refine .inl (fun b => ?_)
  have window : Window b Q := windows t l ne many small b
  suffices Safe.ReadOn H b (B.cut t) ∨ ∃ c, Bare.Endpoint.Local.Calc H {old} c ∧
      ∀ y, Mem (part V) y b → Q y → c y = B.cut t y by
    rcases this with ⟨c,r,q⟩|⟨c,r,q⟩
    · exact by_name H b window (Safe.name R names r a) (fun y m _ => by
        rw [q y m];exact Iff.rfl)
    exact by_name H b window (Safe.name R names r a) (fun y m u => by
      rw [q y m u];exact Iff.rfl)
  by_cases early : t ≤ R5WChart.middle _
  · exact .inl ⟨_,Safe.early W (grid M) prices (Safe.clear_read R names) early,fun _ _ => rfl⟩
  obtain ⟨d,q⟩ := window
  obtain ⟨z,v⟩ := H.model.separate (bel 0 6) (.mem _ _)
    (by simp [bel,Formula.free]) (update (fun _ => b) 6 d) (fun _ _ => False)
  simp (disch := decide) only [bel,Formula.Real,update_self,update_of_ne] at v
  have m (y) : Mem (part V) y z ↔ Mem (part V) y b ∧ Q y := (v y).trans (and_congr_right (q y))
  have act (x) (hx : Mem (part V) x z) (i) : (rows R names).active x i ↔
      (selected R names ad k p h F adm).active x i := by
    have u := (S.inter (execute M S).choose_spec.1 t ne x).mp ((m x).mp hx).2 _ (lt_of_not_ge early)
    exact (and_iff_right u).symm.trans (select_iff R names ad k p h F adm W prices x i).symm
  obtain ⟨c,r,f⟩ := Safe.scan_on W (grid M) prices (Safe.clear_read R names) words
    (Safe.active R names) act t
  exact .inr ⟨c,r,fun y i j => f y ((m y).mpr ⟨i,j⟩)⟩

theorem full (words : Safe.Thresholds W)
    (s : let S := bareSetup R names ad k p h F adm
      BareSteps S (execute M S).choose)
    (later : let S := setup R names ad k p h F adm W prices
      Later S (execute M S).choose) :
    let S := setup R names ad k p h F adm W prices
    let g := (execute M S).choose
    Windows S g ∧ LimitCheck S g := by
  intro S g
  let B := bareSetup R names ad k p h F adm
  have c : R5WChart.Common B S := R5WChart.shared W prices (slots R names) (sheet R names ad k p)
    (data R names ad ((rows R names).bare (grid M)) k (rank R names p))
    (data R names ad (W.scan (grid M) prices) k (rank R names p)) (rank R names p) names h F adm
  have run := (execute M S).choose_spec.1
  have t := (same_steps c (execute M B).choose_spec.1 run).mp s
  have w := all_members run t later
  exact ⟨w,full_of_windows R names ad k p h F adm W prices words w⟩
end
end R5WSample
