import R5WWindowsEscape

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WWindows
open R5WArrivals R5WSample
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WFreeze (Keys rank selected slots)
open R5WChart (grid Event)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  (R : RawModel (Tests V))
variable {n : ℕ} {K : Type} [LinearOrder K] {u : Num V → Old V} {M : Thin.Model true (n+1) V}
  {A : Raw (Tests V)} (names : BareRun.Named M.toHeadData) (ad : Admissible M.toHeadData u)
  (k : Keys V K) (p : Ranking M.toHeadData)
  (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
  (F : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    R4Forest.Tails (Num V) (Old V))
  (adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    F.admissible = Admissible M.toHeadData)
  {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)]
  {L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)}
  {A₁ B C : Type} [LinearOrder A₁] [LinearOrder B] [LinearOrder C]
  {P : R5WKeys.Parts M.toHeadData A₁ B} {alpha : R5WPrices.Alphabet A₁ C}
  {decoder : R5WCode.Decoder n} {a : R5WPrices.Audit R decoder P alpha (selected R names ad k p h F adm)}
  (c : R5WPrices.Archive a L) (prices : ∀ i, Prices (L i))

local notation "S₀" => R5WFreeze.setup R names ad k p h F adm c.groups prices
local notation "Z₀" => c.groups.source prices
local notation "S₁" => R5WSelection.setup R names ad k p h F adm c prices
local notation "g₀" => Classical.choose (execute M S₀)
local notation "cut₀" => R5WSelection.cut R decoder names P c.groups (grid M) prices
local notation "B₀" => R5WFreeze.bareSetup R names ad k p h F adm

variable (priority : OnSquares M (fun x y => (rank R names p).rank x ≤ (rank R names p).rank y))
  (keys : R5WKeys.Reads R P k)
local notation "b₀" => Classical.choose (execute M B₀)
local notation "right₀" => rightCut (R5WChart.vacant M.toHeadData n)

include priority in
theorem bare_rows (key : R5WFreeze.Safe.LocalKey M.toHeadData k) (b : Old V) :
    ∃ d w, Losses b (Bit B₀ b₀ right₀) d ∧ Eval V {nat} old d ∧
      (letI := numOrder M.toHeadData; ∀ i j, i ≤ j → Sub (d i) (d j)) ∧ ∀ i, Mem (part V) (d i) w := by
  have run := (execute M B₀).choose_spec.1
  have read := bit_def B₀ b₀ (right_read (grid M))
  have seen := before R names ad k p h F adm priority key
  letI := numOrder M.toHeadData
  exact rows names read
    (fun _ _ l y => prior_pick M _ run ((R5WChart.bare_strict _).monotone l) y) b
    (fun i => seen _ (R5WChart.bare_before _ i) b)

include priority in
theorem bare (key : R5WFreeze.Safe.LocalKey M.toHeadData k) (s : Ready B₀ b₀ right₀) :
    Windows B₀ b₀ ∧ LimitCheck B₀ b₀ ∧ R5WFreeze.Need R names ad k p h F adm := by
  have run := (execute M B₀).choose_spec.1
  have later : Paid B₀ b₀ := by
    intro t l ne many small
    obtain ⟨q,r,c,d⟩ := vacant_later (B := B₀) b₀ t l ne many small
    exact ⟨q,r,c,.inl (.inl d)⟩
  have pre (t) (l : t < R5WChart.middle _) : SeenAt B₀ b₀ t := before R names ad k p h F adm priority key t l
  have mid := limit run s later (R5WChart.middle _) pre
  have w : Windows B₀ b₀ := by
    rintro t (rfl|l) ne many small
    · exact mid ne many small
    obtain ⟨q,r,c,d⟩ := vacant_later (B := B₀) b₀ t l ne many small
    exact members run ne r c d
  exact ⟨w,bare_of_windows R names ad k p h F adm w,need R names ad k p h F adm priority key mid⟩

include priority keys in
theorem joint (s : Ready B₀ b₀ right₀) (later : Paid S₀ g₀) :
    (Windows B₀ b₀ ∧ LimitCheck B₀ b₀ ∧ R5WFreeze.Need R names ad k p h F adm) ∧
    Windows S₀ g₀ ∧ (∀ t, SeenAt S₀ g₀ t) ∧ R5WLimits.Checks M S₀ g₀ ∧ R5WLimits.Result M S₀ g₀ := by
  have key := R5WKeys.localKey names keys
  have shared : R5WChart.Common B₀ S₀ := R5WChart.shared c.groups prices (slots R names)
    (R5WFreeze.sheet R names ad k p) (B₀).data (S₀).data (rank R names p) names h F adm
  have run := (execute M S₀).choose_spec.1
  have first := (same_right shared (execute M B₀).choose_spec.1 run).mp s
  have q (t : Event Z₀) : Inputs M S₁ t :=
    inputs R (c := cut₀ t) (names' := names) (ad := ad) (p := p) rfl rfl key priority
      (R5WSelection.local_read R decoder names P c.groups (grid M) prices c.paid (fun _ => rfl) rfl t)
  obtain ⟨r,_,_,eq,agree⟩ := R5WSelection.same R names ad k p h F adm c prices
  obtain ⟨w,seen⟩ := all_windows (T := S₁) run r eq (fun t => (agree t).mem)
    (R5WSelection.registered R names ad k p h F adm c prices).1
    (.ofDef (R5WFreeze.Safe.stock R names ad)) q first later
  exact ⟨bare R names ad k p h F adm priority key s,w,seen,
    R5WArrivals.checks R names ad k p h F adm c prices priority keys w,
    R5WArrivals.result R names ad k p h F adm c prices priority keys w⟩

include priority in
theorem bare_escape (key : R5WFreeze.Safe.LocalKey M.toHeadData k) (fail : ¬ Windows B₀ b₀) :
    Barrier B₀ b₀ (R5WChart.middle _) := by
  have run := (execute M B₀).choose_spec.1
  refine barrier run (before R names ad k p h F adm priority key) ?_
  intro mid
  apply fail
  rintro t (rfl|l) ne many small
  · exact mid ne many small
  obtain ⟨q,r,c,d⟩ := vacant_later (B := B₀) b₀ t l ne many small
  exact members run ne r c d

include priority keys in
theorem full_escape (fail : ¬ Windows S₀ g₀) : ∃ t, Barrier S₀ g₀ t := by
  obtain ⟨r,_,_,eq,agree⟩ := R5WSelection.same R names ad k p h F adm c prices
  refine escape (T := S₁) (execute M S₀).choose_spec.1 r eq (fun t => (agree t).mem)
    (R5WSelection.registered R names ad k p h F adm c prices).1
    (.ofDef (R5WFreeze.Safe.stock R names ad)) ?_ fail
  intro t
  exact inputs R (c := cut₀ t) (names' := names) (ad := ad) (p := p) rfl rfl (R5WKeys.localKey names keys) priority
    (R5WSelection.local_read R decoder names P c.groups (grid M) prices c.paid (fun _ => rfl) rfl t)
end
end R5WWindows
