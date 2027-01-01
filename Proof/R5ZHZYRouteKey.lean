import R5ZHZYRouteCount
/-! 从同一条搬移后的整块比较恢复实际键，只借用临时标尺上的序关系。 -/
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
variable (ev : Evidence R H d)
include run ev in
theorem compareSites {j₀ : Num V} (a : Site X (i := i) z s v) (b : Site X (i := j) w t r₀)
    (mx : (X.T W X.startCut).member x) (my : (X.T W X.startCut).member y)
    (load : Load R H x z f) (ld : Load R H y w h) (down : Below R w z) (cp : Copy R H x y (phys R w))
    (ordered : R5WPrices.Ordered R H x) (lo : R5WFreeze.start R z ≤ R.S k)
    (hi : R5WFreeze.start R w ≤ j₀)
    (cmp : Tests V (indexOf decoder.compare.program) (R5WChanges.child R s (phys R z) k)
      (R5WRender.liftTo R (phys R w) (phys R z) (entire R t (phys R w) j₀))) :
    X.k.value x (R.S k) < X.k.value y j₀ := by
  obtain ⟨K,o,⟨scale⟩⟩ := R5WRender.scale R X.ord X.names
  have laws := ev.laws
  have sound := X.checked.sound
  obtain ⟨vx,lx⟩ := a.residual run ev mx load lo
  obtain ⟨vy,ly⟩ := b.residual run ev my ld hi
  have left := R5WRender.image laws sound load (x := x) (fun _ _ _ => Iff.rfl) vx lx
    (R5WRender.self_raised R _ _) a.cap ordered scale X.names
  let c := entire R t (phys R w) j₀
  let q := R5WRender.liftTo R (phys R w) (phys R z) c
  have mov : R5WRender.Raised R (originAt R H y) (originAt R H x) c q := by
    rw [originAt,originAt,address_eq R load,address_eq R ld]
    exact ev.shifts _ _ c (R5WCrossStep.Below.lt R down).le
  have right := R5WRender.image laws sound ld (by rw [originAt,address_eq R ld];exact cp) vy ly mov
    b.cap ordered scale X.names
  have c₁ := (laws (R5WChanges.child R s (phys R z) k) q R.zero).2.1
  have c₂ := (laws q q R.zero).2.1
  rw [X.read.compare,← R5WRender.cut_lt X.complete scale,← WithBot.coe_lt_coe,← left.2,← right.2]
  exact (R5WRender.code laws sound ordered scale X.names).compare decoder X.names ordered left.1 right.1 c₁ c₂
    ((core_pair R decoder c₁ c₂).mp cmp)
end Input
end
end R5ZHZYScan
