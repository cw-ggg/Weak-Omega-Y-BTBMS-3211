import R5ZHZYRouteSite
/-! 用实付阈词计算删长，越过截断行的首字由本切外侧界单独处理。 -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace R5ZHZYScan
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WFreeze R5WBranches R5ZHZYCover R5ZHZYScan.Times
noncomputable section
variable {U I : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {m b : ℕ} {d : Num V → Num V} {u : Num V → Old V}
  [LinearOrder I] {key : Old V → I} {r : Ranking H}
namespace Input
open R5WHistory (Answer Parent Listed reply Attached Reaches)
open R5WChanges (Copy used query OnRoute)
open R5WCrossStep (Below depth)
open R5WReselectSend (Record Bill)
open R5WRender (entire originAt)
variable (X : Input H R d u m b) {W : X.E → Row H} (run : X.Done W)
  {x y f h : Old V} {z w s t v i j k r₀ : Num V}
variable (cols : X.Columns W) {e : X.E}
open R5WChanges (Diff)
open R5WPrices (normal)
include cols in
theorem rateAt (p : (W X.startCut).take x) (l : i < X.Y.len x) :
    X.rate.threshold (due X.code x i) = normal R decoder H X.P.height x (R.S i) := by
  apply X.rate.due_eq (D := decoder) (fun _ => rfl) X.names l ((X.reading cols x p).short (X.bound x))
  intro t lt
  have h := (stop_at R X.names x).choose_spec.2 _ ((R5WKeys.num_order X.names _ _ R.less).mpr lt)
  exact (R5WPrices.zero_at X.sound X.complete X.names X.checked X.alphabet x t).1 h.2

include run cols in
theorem beyond (my : (X.retained W e).member y) (g : Gate e)
    (l : X.Y.len y < R5WKeys.lengthAt R H y) :
    Diff (X.rate.threshold e) (normal R decoder H X.P.height y (R.S (X.Y.len y))) := by
  obtain ⟨p,h⟩ := WithBot.ne_bot_iff_exists.mp ((R5WKeys.live R X.P.height y (X.Y.len y) (H := H)).mpr l)
  have low := (X.prices run cols e).outside g y my _ rfl p h.symm
  change X.rate.threshold e R.zero < ↑(ofLex p).2 at low
  rw [R5WKeys.second R X.P.height h.symm] at low
  have v := (X.reading cols y my.2).short ((R5WBlocks.next R).mpr l)
  exact ⟨R.zero,fun _ h => ((R5WBlocks.zero_le R _).not_gt h).elim,
    low.trans_le (v.push.last.ge.trans (v.anti (R5WBlocks.zero_le R _)))⟩

include run cols in
theorem debit (mx : (X.retained W e).member x) (my : (X.retained W e).member y)
    (du : due X.code x i = e) (next : X.cursor e x = R.S i) (l : j < R5WKeys.lengthAt R H y) :
    j < X.cursor e y ↔ ¬ Diff (normal R decoder H X.P.height x (R.S i)) (normal R decoder H X.P.height y (R.S j)) := by
  have a := (X.layout.slot X.rising e x i).mp ((R5WKeys.num_order X.names _ _ R.less).mpr
    (show i < X.cursor e x by rw [next,R5WBlocks.lt_next]))
  have g : Gate e := du ▸ gate_due (c := X.code) x i
  rw [← X.rateAt cols mx.2 ((R5WKeys.num_order X.names _ _ R.less).mp a.1),du,
    ← R5WKeys.num_order X.names _ _ R.less,X.layout.slot]
  by_cases p : j < X.Y.len y
  · have w := (R5WKeys.num_order X.names _ _ R.less).mpr p
    have t := gate_due (c := X.code) y j
    rw [← X.rateAt cols my.2 p]
    constructor
    · intro s diff
      rcases s.2.eq_or_lt with eq|q
      · rw [eq] at diff; exact R5WKeys.diff_irrefl _ diff
      exact R5WKeys.diff_irrefl _ (R5WKeys.diff_trans diff (X.rate.rise X.names _ _ t g q))
    exact fun n => ⟨w,le_of_not_gt fun q => n (X.rate.rise X.names _ _ g t q)⟩
  have z := le_of_not_gt p
  have high := X.beyond run cols my g (z.trans_lt l)
  refine iff_of_false (fun b => p ((R5WKeys.num_order X.names _ _ R.less).mp b.1)) (fun no => no ?_)
  rcases z.eq_or_lt with rfl|s
  · exact high
  exact R5WKeys.diff_trans high (((X.reading cols y my.2).short ((R5WBlocks.next R).mpr l)).rise
    ((R5WBlocks.lt_next R).mpr ((R5WBlocks.next R).mpr s)))
end Input
end
end R5ZHZYScan
