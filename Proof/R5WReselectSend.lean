import R5WReselectSendKey
import R5WReselectBridge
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

theorem congruent {B : Decoder n} (eq : D.compare = B.compare) (p : Num V) :
    (check B).check R p ↔ (check D).check R p := by
  have same : R5WPrices.maxima D = R5WPrices.maxima B := by
    cases D;cases B
    simp only at eq
    subst_vars
    rfl
  simp only [check,Check,Scan,Test,Bill,R5WLinkPrices.Law,R5WLinkPrices.Earlier,R5WLinkPrices.Below,
    R5WLinkPrices.Hit,R5WLinkPrices.total,R5WPrices.count,R5WPrices.keep,eq,same]

/-- 末切保留和最小坏名约束用于沿回复链找到实际选中项。 -/
theorem actual (test : ∀ i, Check R D (X.d i)) : Paid.Send X d := by
  intro a keep u e adj x pick was low fall
  have restrict (y) (my : (T₀ e).member y) : (retained X d e).member y :=
    ⟨my,((S₀).inter run₀ e ⟨⟨_,adj.1⟩⟩ _).mp my _ (((S₀).bottom u).trans_lt adj.1)⟩
  have mx := restrict _ (R5WChanges.survives run₀ adj pick)
  change R5WFreeze.label R H₀ x ((scan₀).cut u x) = ↑a at was
  have ne : (scan₀).cut u x ≠ (scan₀).cut e x := by
    intro eq
    rw [eq] at was
    exact fall.ne was
  obtain ⟨_,due,_,next⟩ := (panel X d).changed adj x ne
  obtain ⟨z,f,load,p,par,slot⟩ := (R5WFreeze.label_iff R).mp was
  obtain ⟨j,s,v,b⟩ := frame X d mx.2 load
  obtain ⟨y,h⟩ : ∃ y, Answer R (head R z) ((scan₀).cut e x) y := by
    by_cases l : (scan₀).cut e x < len R (head R z)
    · exact ⟨_,.inl ⟨l,rfl⟩⟩
    exact ⟨_,.inr ⟨l,rfl⟩⟩
  obtain ⟨used,now,_⟩ := readAnswer X d mx load (x := x) (fun _ _ _ => Iff.rfl) h
  rw [← b.lines _ (.inl rfl)] at par h
  rw [next] at h
  let step : R5WChanges.Drop R (S₀) g₀ e x a := ⟨_,s,_,_,_,p,y,b.listed,b.bound,base_le R _ _,par,h,
    ledger ma ph run₀ mx.2 load,.inr ⟨_,_,rfl,⟨_,_,load,slot⟩⟩,used,
    R5WChanges.here R ⟨_,_,load,slot⟩,now,fun i w lt rec m =>
      aligned X d test b mx load par.1 due next i w lt rec (restrict _ m)⟩
  have full : R5WChanges.Full R (X.d j) := (X.history.finalCheck j).2.2.2.2.2.2.2.2.1
  obtain ⟨q,l,le⟩ := low
  obtain ⟨i,w,path,rel,sel,exit,eq⟩ := step.find run₀ (X.src.inspect j) full
    (R5WChanges.retained run₀ keep (R5WChart.top Z₀ e)) fall q l le
  refine ⟨w,sel,eq,strict X d test b mx load par.1 due next par path.2.1 ?_ rel (restrict _ (present run₀ sel))⟩
  exact exit.symm ▸ step.current
end
end R5WReselectSend

namespace R5WReselect.Paid
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second
open R5WRegister R5WCode R5WHistory R5WReselectSend
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {n : ℕ} {M : Thin.Model true (n+1) V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {B D : Decoder n} {Q : Extra n} {A₀ : Raw (Tests V)}

theorem sendOf (X : Request M R D Q A₀) (d : X.PriceData) (eq : D.compare = B.compare)
    (checked : ∀ i, (check B).check R (X.d i)) : Send X d :=
  R5WReselectSend.actual X d fun i => (congruent eq _).mp (checked i)

theorem send (X : Request M R D (R5WCrossJoin.query D ((check B).and Q)) A₀)
    (d : X.PriceData) (eq : D.compare = B.compare) : Send X d := by
  apply sendOf X d eq
  intro i
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := R5WTapes.project (X.history.finalCheck i)
  exact h.1

/-- 直接作为 `R5WReselectReview.checked_endpoint` 的发送者参数。 -/
theorem sendProof :
    ∀ {n : ℕ} (B D : Decoder n) (Q : Extra n), D.compare = B.compare →
      ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true (n+1) V),
        letI := numOrder M.toHeadData
        ∀ [Zero (Num V)] (R : RawModel (Tests V))
          (X : Request M R D (R5WCrossJoin.query D ((check B).and Q)) R.toRaw) (d : X.PriceData),
          Send X d := by
  intro n B D Q eq U V M _ R X d
  letI := numOrder M.toHeadData
  exact send X d eq
end
end R5WReselect.Paid
