import R5WReselectSendCursor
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
open R5WChanges (query count Boundary)
open R5WRender (entire originAt)
variable (test : ∀ i, Check R D (X.d i)) {e : Event (d.archive.groups.source d.price)} (a : Frame X (i := i) z s v)
    (mx : (retained X d e).member x) (load : Load R M.toHeadData x z f)
    (l : k < len R (get R s (phys R z))) (due : (d.archive.groups.scan (R5WChart.grid M) d.price).due x k = e) (next : (d.archive.groups.scan (R5WChart.grid M) d.price).cut e x = R.S k)
include test a mx load l due next

/-- 在同一条已选回复上同时比较抬高后的整块和全深度重量。 -/
theorem strict {p b : Num V} (par : Parent R (get R s (phys R z)) k b)
    (path : Reaches R (R5WChanges.query R s (phys R z) k) b p)
    (ans : Answer R (get R s (phys R z)) (R.S k) (reply R (R5WChanges.query R s (phys R z) k) p))
    (rec : Record R H₀ x z p y) (my : (retained X d e).member y) :
    (T₀ e).key x < (T₀ e).key y ∧ (T₀ e).size x < (T₀ e).size y := by
  obtain ⟨w,h,ld,down,rfl,cp⟩ := rec
  constructor
  case right =>
    have phy := R5WCrossSize.picked_physical ma ph run₀ X.src X.pool my.2 ld
    change X.costOpen.size x < X.costOpen.size y
    rw [Request.costOpen,R5WCrossSize.rank_at R X.names X.p load,R5WCrossSize.rank_at R X.names X.p ld]
    exact R5WPool.cast_order R X.names (R5WCrossSize.below R phy down)
  obtain ⟨_,t,_,b⟩ := frame X d my.2 ld
  have cut := cursor X d test a mx load l due next b my ld down cp
  have cmp := (a.bill test b down l _ R.zero).2 par path ans
  rw [← cut] at cmp
  obtain ⟨_,_,laws,sound,_,shifts,_⟩ := R5WTapes.checked X.names X.history X.old X.fall X.src.marked
  have ordered := R5WCrossStep.ordered ma ph run₀ mx.2
  obtain ⟨vx,lx⟩ := a.residual d mx.2 load (lower X d mx.2 load e)
  rw [next] at vx lx
  obtain ⟨vy,ly⟩ := b.residual d my.2 ld (lower X d my.2 ld e)
  have left := R5WRender.image laws sound load (x := x) (fun _ _ _ => Iff.rfl) vx lx
    (R5WRender.self_raised R _ _) a.cap ordered X.s X.names
  let c := entire R t (phys R w) ((scan₀).cut e y)
  let q := R5WRender.liftTo R (phys R w) (phys R z) c
  have mov : R5WRender.Raised R (originAt R H₀ y) (originAt R H₀ x) c q := by
    rw [originAt,originAt,address_eq R load,address_eq R ld]
    exact shifts _ _ c (R5WCrossStep.Below.lt R down).le
  have right := R5WRender.image laws sound ld (by rw [originAt,address_eq R ld];exact cp) vy ly mov
    b.cap ordered X.s X.names
  have c₁ := (laws (R5WChanges.child R s (phys R z) k) q R.zero).2.1
  have c₂ := (laws q q R.zero).2.1
  change X.k.value x ((scan₀).cut e x) < X.k.value y ((scan₀).cut e y)
  rw [next,X.value,X.value,← left.2,← right.2]
  exact (R5WRender.code laws sound ordered X.s X.names).compare D X.names ordered left.1 right.1 c₁ c₂
    ((core_pair R D c₁ c₂).mp cmp)
end
end R5WReselectSend
