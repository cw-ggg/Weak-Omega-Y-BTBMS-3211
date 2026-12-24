import R5WReselectSendRead
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace R5WReselectSend
open R5WReselect R5WReselect.Paid
open R5WLate
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open R5WArrivals R5WChart R5KProgram R5WCode R5WHistory
open R5WFreeze (slots)
open R5WSelection (Covers refill Agree)
open R5WCrossStep (sheet)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {n : ℕ} {M : Thin.Model true (n+1) V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {D : R5WCode.Decoder n} {Q : Extra n} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) (d : X.PriceData)

local notation "S₀" => setup X d
local notation "Z₀" => d.archive.groups.source d.price
local notation "scan₀" => d.archive.groups.scan (grid M) d.price
local notation "g₀" => Classical.choose (execute M S₀)

local notation "H₀" => M.toHeadData
open R5WInternal R5WKeys R5WFreeze R5WBranches R5WModelReview
open Classical
local notation "ma" => R5WCrossStep.same R X.names X.ad X.k X.costOpen X.h X.F X.adm d.archive.groups d.price
local notation "ph" => R5WCrossStep.first R X.names X.ad X.k X.costOpen X.h X.F X.adm d.archive.groups d.price
local notation "run₀" => And.left (Classical.choose_spec (execute M S₀))
local notation "pick₀" => Setup.picked S₀ (view V g₀) (Setup.first S₀)
local notation "T₀" => Setup.actual S₀ (view V g₀)
open R5WCrossStep (Below depth)
open R5WChanges (present Copy lookup used)
variable {x y f h : Old V} {z w s t v i j k r : Num V}
open R5WPrices (normal bare)
open R5WChanges (Diff)
local notation "word₀" => normal R D H₀ X.P.height
local notation "cap₀" => X.trim.alpha.cap 0

theorem ticket (p : pick₀ x) (l : i < X.rows.len x) :
    d.archive.paid.threshold d.price ((scan₀).due x i) = word₀ x (R.S i) := by
  apply d.archive.paid.due d.price (D := D) (fun _ => rfl) X.names l ((read X d p).short (bound X x))
  intro t lt
  have h := (stop_at R X.names x).choose_spec.2 _ ((num_order X.names _ _ R.less).mpr lt)
  exact (R5WPrices.zero_at X.sound X.top X.names X.b X.trim x t).1 h.2

theorem overshoot {e : Event Z₀} (m : (retained X d e).member y) (g : R5WChart.Gate _ e)
    (l : X.rows.len y < lengthAt R H₀ y) :
    Diff (d.archive.paid.threshold d.price e) (word₀ y (R.S (X.rows.len y))) := by
  obtain ⟨b,q⟩ := boundary X d m.1 l
  have z : cap₀ < X.P.height y (X.rows.len y) := by
    apply (R5WPrices.zero_at X.sound X.top X.names X.b X.trim _ _).2
    rw [q] at l ⊢
    exact fun u => (stop_at R X.names y).choose_spec.1 ⟨l,u⟩
  have low : d.archive.paid.threshold d.price e R.zero ≤ ↑(cap₀) := by
    have h (i : Num V) : bare (cap₀) i R.zero ≤ ↑(cap₀) := by
      unfold R5WPrices.bare;split
      · exact le_rfl
      exact bot_le
    rcases g with rfl|⟨i,w,rfl⟩|⟨r,rfl⟩
    · rw [d.archive.paid.first_at]; exact h _
    · rw [d.archive.paid.empty_at];exact h _
    exact (b.not_gt (R5WChart.by_row _ (by simp [R5WChart.row,R5WChart.paid,R5WChart.middle,R5WChart.site,R5WChart.single]))).elim
  have v := (read X d m.2).short ((R5WBlocks.next R).mpr l)
  exact ⟨R.zero,fun _ h => ((R5WBlocks.zero_le R _).not_gt h).elim,
    (low.trans_lt (WithBot.coe_lt_coe.mpr z)).trans_le (v.push.last.ge.trans (v.anti (R5WBlocks.zero_le R _)))⟩

theorem spent {e : Event Z₀} (mx : (retained X d e).member x) (my : (retained X d e).member y)
    (due : (scan₀).due x i = e) (next : (scan₀).cut e x = R.S i) (l : j < R5WKeys.lengthAt R (H₀) y) :
    (scan₀).spent e y j ↔ ¬ Diff (word₀ x (R.S i)) (word₀ y (R.S j)) := by
  have lt := (R5WKeys.num_order X.names i ((scan₀).cut e x) R.less).mpr (by rw [next,R5WBlocks.lt_next])
  have a := ((scan₀).slot e x i).mp lt
  have g := (scan₀).gate x i a.1
  rw [due] at g
  rw [← ticket X d mx.2 ((R5WKeys.num_order X.names _ _ R.less).mp a.1),due]
  by_cases h : j < X.rows.len y
  · have w := (R5WKeys.num_order X.names _ _ R.less).mpr h
    have t := (scan₀).gate y j w
    rw [← ticket X d my.2 h]
    constructor
    · intro s diff
      rcases s.2.eq_or_lt with eq|q
      · rw [eq] at diff; exact R5WKeys.diff_irrefl _ diff
      exact R5WKeys.diff_irrefl _ (R5WKeys.diff_trans diff (d.archive.paid.rise X.names d.price _ _ t g q))
    exact fun n => ⟨w,le_of_not_gt fun q => n (d.archive.paid.rise X.names d.price _ _ g t q)⟩
  have z := le_of_not_gt h
  have high := overshoot X d my g (z.trans_lt l)
  refine iff_of_false (fun b => h ((R5WKeys.num_order X.names _ _ R.less).mp b.1)) (fun no => no ?_)
  rcases z.eq_or_lt with rfl|s
  · exact high
  exact R5WKeys.diff_trans high (((read X d my.2).short ((R5WBlocks.next R).mpr l)).rise
    ((R5WBlocks.lt_next R).mpr ((R5WBlocks.next R).mpr s)))
end
end R5WReselectSend
