import R5ZHZYRoutePath
/-! 同层和跨层复用都查第零格的同一笔发送账单。 -/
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
open R5WCrossStep (Child Step Valid below_pr zero_load push_load inherit_slots)
open R5WTerminal (Has Chain Inherit lenAt kid Output markHigh)
variable {a a₀ : O H} {q t₀ : Old V}
open R5WChanges (lookup)
open R5WTerminal (bare_reply)
open R5WTapes (nonempty)
variable (ev : Evidence R H d)
include run ev in
/-- 首切的旧票沿同一查询回读。未要求重用孩子本身也被选中。 -/
theorem reuseKey {t : Old V} {v z w p : Num V}
    (sel : (W X.startCut).take x) (ld : Load R H x v f) (chain : Chain H x t)
    (pick : (W X.startCut).take t) (load : Load R H t z h) (live : (X.T W X.startCut).member y) (ly : Load R H y w h)
    (step : Below R v w) (down : Below R z w)
    (par : Parent R (head R w) R.zero (phys R v)) (repW : Reply R (head R w) p)
    (rep : Reply R (head R z) p) (lo : p < phys R v) : (X.T W X.startCut).key y < (X.T W X.startCut).key t := by
  obtain ⟨i,src,nz⟩ := X.sourceAt run pick load
  obtain ⟨s,_,a⟩ := X.siteOf down.2.1 (down.2.2.1.symm.trans src) nz
  obtain ⟨s',_,b⟩ := X.siteOf down.1 src nz
  have lines := a.lines
  have ls := a.listed
  have small := R5WCrossStep.Below.lt R down
  obtain ⟨bareW,second⟩ := repW.resolve_right fun u => lo.ne (first_eq R u.2 par)
  have wz := lines w (.inl rfl)
  have zz := lines z (.inr down)
  have hi : phys R w < len R s := by rw [a.attached.1];exact R5WBlocks.shift_strict R _ down.2.1.2.1
  have parent : R5WHistory.Parent R (get R s (phys R w)) R.zero (phys R v) := by rw [wz];exact par
  let ask := R5WChanges.query R s (phys R w) R.zero
  have read (l) (lt : l < phys R w) (j) : R5WHistory.reply R ask l = R.S j ↔ Reply R (get R s l) j := by
    unfold ask;rw [bare_reply R (ev.query i) ls hi parent.1 (by rw [wz];exact bareW) lt,
      ((X.src.simple i).simple ls hi).once lt.le,rep_iff]
  have reach := path X run sel chain load ld step down ((full_check ev.book i).atRow ls hi parent)
    read (fun q e => lines _ (.inr e))
  have ans : R5WHistory.Answer R (get R s (phys R w)) R.one (R5WHistory.reply R ask (phys R z)) := by
    rw [wz,(read _ small _).mpr (by rw [zz];exact rep)]
    exact .inl ⟨second.1,second.2.symm⟩
  have strict : StrictMonoOn (lookup R H y) (used R H y) := by
    rintro i (rfl|⟨a,p,rfl,h⟩) j (rfl|⟨b,q,rfl,k⟩) l
    · exact (lt_irrefl _ l).elim
    · rw [R5WChanges.none,R5WChanges.here R k];exact WithBot.bot_lt_coe _
    · exact ((R5WBlocks.zero_le R _).not_gt l).elim
    rw [R5WChanges.here R h,R5WChanges.here R k,WithBot.coe_lt_coe]
    exact X.slot_lt run pick ((R5WBlocks.next R).mp ((R5WBlocks.lt_next R).mp l))
      ((Load.slot R load).mpr ((Load.slot R ly).mp h)) ((Load.slot R load).mpr ((Load.slot R ly).mp k))

  have cmp := (a.bill ev b down parent.1 _ R.zero).2 parent reach ans
  have ok := ev.bare s (phys R w) (phys R z) (by rw [wz];exact nonempty repW)
    (by rw [wz];exact bareW) (by rw [zz];exact nonempty rep)
  have counted := (R5WChanges.Boundary.read R (ev.boundary i) ls hi parent.1 small).1.2
  have eq : entire R s' (phys R z) (R5WChanges.count R s (phys R w) R.zero (phys R z)) =
      entire R s' (phys R z) (R5WFreeze.start R z) := by
    unfold entire R5WFreeze.start
    rw [show get R s' (phys R z) = get R s (phys R z) from (b.lines _ (.inl rfl)).trans zz.symm,← counted]
    by_cases q : R.right (get R (head R z) R.zero) = R.zero
    · rw [if_pos q]; exact congrArg _ (ok.1 (by rw [zz];exact q))
    rw [if_neg q];exact congrArg _ (ok.2 (by rw [zz];exact q))
  rw [eq] at cmp
  change X.k.value y (X.cursor X.startCut y) < X.k.value t (X.cursor X.startCut t)
  rw [X.initial _ _ _ ly _ repW,X.initial _ _ _ load _ rep]
  have low : R5WFreeze.start R w = R.S R.zero := by rw [R5WFreeze.start,if_pos bareW];rfl
  rw [low]
  exact X.compareSites run ev a b live (Plan.present run.run pick) ly load down
    (fun _ _ _ => (Load.slot R load).trans (Load.slot R ly).symm) strict low.le le_rfl cmp
end Input
end
end R5ZHZYScan
