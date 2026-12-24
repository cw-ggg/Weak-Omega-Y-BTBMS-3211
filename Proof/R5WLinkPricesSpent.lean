import R5WLinkPricesCheck
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WLinkPrices
open R5WPrices
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WChanges R5WFreeze R5WLogic Classical
open R5WChart (grid Event Groups Rows middle)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A C B K : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {n : Nat} {D : R5WCode.Decoder n} [LinearOrder A] [LinearOrder C] [LinearOrder B] [LinearOrder K]
  {F : Alphabet A C} {u : Num V → Old V} {M : Thin.Model true (n+1) V}
  {Q : Raw (Tests V)} {names : BareRun.Named M.toHeadData} {ad : Admissible M.toHeadData u}
  {k : Keys V K} {p : Ranking M.toHeadData}
  {h : letI := numOrder M.toHeadData; KeyDecode.Numbers Q}
  {J : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    R4Forest.Tails (Num V) (Old V)}
  {adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    J.admissible = Admissible M.toHeadData}
  {P : R5WKeys.Parts M.toHeadData A B}
  {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)] {L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)}
  {a : Audit R D P F (selected R names ad k p h J adm)} (c : Archive a L)
  (price : ∀ i, R5WLogic.Prices (L i))

local notation "Y" => selected R names ad k p h J adm
local notation "S" => setup R names ad k p h J adm c.groups price
local notation "T" => Setup.actual (S) (view V (Exists.choose (execute M (S))))
local notation "L₀" => c.groups.scan (grid M) price
local notation "H₀" => M.toHeadData
local notation "word₀" => normal R D (H₀) P.height

variable {e : Event (c.groups.source price)} {x y : Old V} {i j : Num V}

theorem bound (x : Old V) : (Y).len x ≤ R5WKeys.lengthAt R (H₀) x := by
  rcases Archive.len_cases (R := R) (names := names) (ad := ad) (k := k) (p := p) (h := h)
      (J := J) (adm := adm) x with e|e
  · exact e.le
  rw [e]
  exact le_of_not_gt fun t => ((stop_at R names x).choose_spec.2 _ ((R5WKeys.num_order names _ _ R.less).mpr t)).1.false

variable (read : ∀ x, ((setup R names ad k p h J adm c.groups price).actual (view V (execute M (setup R names ad k p h J adm c.groups price)).choose) e).member x → Reads R D (col R M.toHeadData x) (P.height x) (R5WKeys.lengthAt R M.toHeadData x))
  (zero : ∀ x, ((setup R names ad k p h J adm c.groups price).actual (view V (execute M (setup R names ad k p h J adm c.groups price)).choose) e).member x → ∀ i < R5WKeys.lengthAt R M.toHeadData x,
    (val R (col R M.toHeadData x) i = R.zero → P.height x i = F.cap 0) ∧
    (val R (col R M.toHeadData x) i ≠ R.zero → F.cap 0 < P.height x i))
include read zero

theorem ticket (live : (T e).member x) (l : i < (Y).len x) :
    c.paid.threshold price ((L₀).due x i) = word₀ x (R.S i) := by
  apply c.paid.due price (D := D) (fun _ => rfl) names l ((read x live).short (bound x))
  intro t lt
  have h := (stop_at R names x).choose_spec.2 _ ((R5WKeys.num_order names _ _ R.less).mpr lt)
  exact (zero x live t h.1).1 h.2

theorem overshoot (m : (T e).member y) (g : R5WChart.Gate _ e)
    (l : (Y).len y < R5WKeys.lengthAt R (H₀) y) :
    Diff (c.paid.threshold price e) (word₀ y (R.S ((Y).len y))) := by
  obtain ⟨b,q⟩ := c.boundary price m l
  have z : F.cap 0 < P.height y ((Y).len y) := by
    apply (zero _ m _ l).2
    rw [q] at l ⊢
    exact fun u => (stop_at R names y).choose_spec.1 ⟨l,u⟩
  have low : c.paid.threshold price e R.zero ≤ ↑(F.cap 0) := by
    have h (i : Num V) : bare (F.cap 0) i R.zero ≤ ↑(F.cap 0) := by
      unfold bare;split
      · exact le_rfl
      exact bot_le
    rcases g with rfl|⟨i,w,rfl⟩|⟨r,rfl⟩
    · rw [c.paid.first_at]; exact h _
    · rw [c.paid.empty_at];exact h _
    exact (b.not_gt (R5WChart.by_row _ (by simp [R5WChart.row,R5WChart.paid,middle,R5WChart.site,R5WChart.single]))).elim
  have v := (read y m).short ((R5WBlocks.next R).mpr l)
  exact ⟨R.zero,fun _ h => ((R5WBlocks.zero_le R _).not_gt h).elim,
    (low.trans_lt (WithBot.coe_lt_coe.mpr z)).trans_le (v.push.last.ge.trans (v.anti (R5WBlocks.zero_le R _)))⟩

theorem spent (mx : (T e).member x) (my : (T e).member y)
    (due : (L₀).due x i = e) (next : (L₀).cut e x = R.S i) (l : j < R5WKeys.lengthAt R (H₀) y) :
    (L₀).spent e y j ↔ ¬ Diff (word₀ x (R.S i)) (word₀ y (R.S j)) := by
  have lt := (R5WKeys.num_order names i ((L₀).cut e x) R.less).mpr (by rw [next,R5WBlocks.lt_next])
  have a := ((L₀).slot e x i).mp lt
  have g := (L₀).gate x i a.1
  rw [due] at g
  rw [← ticket c price read zero mx ((R5WKeys.num_order names _ _ R.less).mp a.1),due]
  by_cases h : j < (Y).len y
  · have w := (R5WKeys.num_order names _ _ R.less).mpr h
    have t := (L₀).gate y j w
    rw [← ticket c price read zero my h]
    constructor
    · intro s d
      rcases s.2.eq_or_lt with eq|q
      · rw [eq] at d; exact R5WKeys.diff_irrefl _ d
      exact R5WKeys.diff_irrefl _ (R5WKeys.diff_trans d (c.paid.rise names price _ _ t g q))
    exact fun n => ⟨w,le_of_not_gt fun q => n (c.paid.rise names price _ _ g t q)⟩
  have z := le_of_not_gt h
  have d := overshoot c price read zero my g (z.trans_lt l)
  refine iff_of_false (fun b => h ((R5WKeys.num_order names _ _ R.less).mp b.1)) (fun no => no ?_)
  rcases z.eq_or_lt with rfl|s
  · exact d
  exact R5WKeys.diff_trans d (((read _ my).short ((R5WBlocks.next R).mpr l)).rise
    ((R5WBlocks.lt_next R).mpr ((R5WBlocks.next R).mpr s)))
end
end R5WLinkPrices
