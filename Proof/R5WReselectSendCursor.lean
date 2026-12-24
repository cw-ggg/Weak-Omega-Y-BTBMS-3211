import R5WReselectSendPrices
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

theorem cursor (b : Frame X (i := j) w t r) (my : (retained X d e).member y) (ld : Load R M.toHeadData y w h)
    (down : Below R w z) (cp : Copy R H₀ x y (phys R w)) :
    (d.archive.groups.scan (R5WChart.grid M) d.price).cut e y = R5WChanges.count R s (phys R z) k (phys R w) := by
  have lt := R5WCrossStep.Below.lt R down
  have sw := a.lines _ (.inr down)
  have sz := a.lines _ (.inl rfl)
  obtain ⟨ok,laws,_,rules,boundary,_⟩ := R5WLinkPrices.checked_layers R X.names X.history.finalCheck X.old X.fall
  have eq (p) : p < (d.archive.groups.scan (R5WChart.grid M) d.price).cut e y ↔ p < R5WChanges.count R s (phys R z) k (phys R w) := by
    rw [← (num_order X.names _ _ R.less), (d.archive.groups.scan (R5WChart.grid M) d.price).slot]
    by_cases g : p < len R (get R s (phys R w))
    case neg =>
      have cut := (Boundary.read R (boundary i) a.listed a.bound l lt).1.1
      refine iff_of_false (fun q => g ?_) (fun h => g (h.trans_le cut))
      have bnd := ((num_order X.names _ _ R.less).mp q.1).trans_le (bound X y)
      rw [sw];rwa [lengthAt,address_eq R ld] at bnd
    have law := (a.bill test b down l R.zero p).1 g
    have lo : p < lengthAt R H₀ y := by rw [lengthAt,address_eq R ld,← sw];exact g
    have hi : k < lengthAt R H₀ x := by rw [lengthAt,address_eq R load,← sz];exact l
    have le : originAt R H₀ y ≤ originAt R H₀ x := by
      rw [originAt,originAt,address_eq R load,address_eq R ld];exact lt.le
    have copy : Copy R H₀ x y (originAt R H₀ y) := by rwa [originAt,address_eq R ld]
    have cross := R5WLinkPrices.cross (R5WCrossStep.ordered ma ph run₀ mx.2) ok.sound laws X.top rules
      (a.support d mx.2 load) (b.support d my.2 ld) le copy hi lo
    simp only [R5WLinkPrices.origin,R5WPrices.col,address_eq R load,address_eq R ld] at cross
    refine (spent X d mx my due next lo).trans ?_
    rw [R5WLinkPrices.Law,sz,sw,cross] at law
    exact law.symm
  exact le_antisymm (le_of_not_gt fun h => ((eq _).mp h).false)
    (le_of_not_gt fun h => ((eq _).mpr h).false)

theorem aligned (p : Num V) (y : Old V) (lt : p < phys R z) (rec : Record R H₀ x z p y)
    (my : (retained X d e).member y) :
    let out := reply R (R5WChanges.query R s (phys R z) k) p
    used R H₀ x out ∧ R5WChanges.lookup R H₀ x out = (T₀ e).name y ∧ ∀ j, out = R.S j → j < p := by
  obtain ⟨_,_,_,_,boundary,_⟩ := R5WLinkPrices.checked_layers R X.names X.history.finalCheck X.old X.fall
  have ans := (Boundary.read R (boundary i) a.listed a.bound l lt).2
  obtain ⟨w,h,ld,down,rfl,cp⟩ := rec
  obtain ⟨_,_,_,b⟩ := frame X d my.2 ld
  rw [← cursor X d test a mx load l due next b my ld down cp,a.lines _ (.inr down)] at ans
  exact readAnswer X d my ld cp ans
end
end R5WReselectSend
