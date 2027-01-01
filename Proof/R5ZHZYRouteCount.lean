import R5ZHZYRouteRead
/-! 新切游标与回复链删长逐下标相等，包含内部非标准下标。 -/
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
open R5WKeys (lengthAt num_order)
open R5WChanges (Boundary)
variable (cols : X.Columns W) (ev : Evidence R H d) {e : X.E} (a : Site X (i := i) z s v)
    (mx : (X.retained W e).member x) (load : Load R H x z f)
    (l : k < len R (get R s (phys R z))) (du : due X.code x k = e) (next : X.cursor e x = R.S k)
include run cols ev a mx load l du next
theorem count_eq (b : Site X (i := j) w t r₀) (my : (X.retained W e).member y) (ld : Load R H y w h)
    (down : Below R w z) (cp : Copy R H x y (phys R w)) :
    X.cursor e y = R5WChanges.count R s (phys R z) k (phys R w) := by
  have lt := R5WCrossStep.Below.lt R down
  have sw := a.lines _ (.inr down)
  have sz := a.lines _ (.inl rfl)
  have eq (p) : p < X.cursor e y ↔ p < R5WChanges.count R s (phys R z) k (phys R w) := by
    by_cases g : p < len R (get R s (phys R w))
    case neg =>
      have cut := (Boundary.read R (ev.boundary i) a.listed a.bound l lt).1.1
      refine iff_of_false (fun q => g ?_) (fun h => g (h.trans_le cut))
      have bnd := ((num_order X.names _ _ R.less).mp ((X.layout.slot X.rising e y p).mp ((num_order X.names _ _ R.less).mpr q)).1).trans_le (bound X y)
      rw [sw];rwa [lengthAt,address_eq R ld] at bnd
    have law := (a.bill ev b down l R.zero p).1 g
    have lo : p < lengthAt R H y := by rw [lengthAt,address_eq R ld,← sw];exact g
    have hi : k < lengthAt R H x := by rw [lengthAt,address_eq R load,← sz];exact l
    have le : originAt R H y ≤ originAt R H x := by
      rw [originAt,originAt,address_eq R load,address_eq R ld];exact lt.le
    have copy : Copy R H x y (originAt R H y) := by rwa [originAt,address_eq R ld]
    have cross := R5WLinkPrices.cross (X.ordered run mx.2) X.checked.sound ev.laws X.complete ev.shifts
      (a.support run ev (Plan.present run.run mx.2) load) (b.support run ev (Plan.present run.run my.2) ld) le copy hi lo
    simp only [R5WLinkPrices.origin,R5WPrices.col,address_eq R load,address_eq R ld] at cross
    refine (X.debit run cols mx my du next lo).trans ?_
    rw [R5WLinkPrices.Law,sz,sw,cross] at law
    exact law.symm
  exact le_antisymm (le_of_not_gt fun h => ((eq _).mp h).false)
    (le_of_not_gt fun h => ((eq _).mpr h).false)
end Input
end
end R5ZHZYScan
