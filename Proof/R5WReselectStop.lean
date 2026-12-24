import R5WReselectLate
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace R5WReselect.Paid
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
local notation "cut₀" => R5WSelection.cut R D X.names X.P d.archive.groups (grid M) d.price
local notation "g₀" => Classical.choose (execute M S₀)

local notation "S₁" => full X d
local notation "read₀" => readable X d
local notation "w₀" => covers X d
local notation "H₀" => M.toHeadData
theorem result : R5WLimits.Result M S₁ g₀ := by
  obtain ⟨run,_,_,eq,agree⟩ := same X d
  obtain ⟨w,seen⟩ := windows X d
  have t (u) : SeenAt S₁ g₀ u := by unfold SeenAt; rw [← eq]; exact seen u
  refine R5WLimits.five run scan₀ (rest X d) ⟨physical X d,?_,?_,?_⟩
  · exact fun _ _ a _ b _ => incoming (inputs X d _) (inputs X d _) (t _) a b
  · exact fun _ a _ b _ => incoming (inputs X d _) (inputs X d _) (t _) a b
  intro u z ne many small a _
  refine .inl (fun b => ?_)
  have m : Window b ((S₁).actual (view V g₀) u).member := by
    obtain ⟨s,h⟩ := w u z ne many small b
    exact ⟨s,fun y l => (h y l).trans ((agree u).mem y)⟩
  exact R5WSample.by_name H₀ b m (R5WFreeze.Safe.name R X.names (localCut X d u) a) (fun _ _ _ => Iff.rfl)

/-- 换名、发送者、末切身体均在本次付价执行的原扫描上表述。 -/
abbrev Remaining := R5WSelection.Remaining (S₀) g₀ (R5WChart.last _) X.closed

theorem candidate :
    let S := S₁
    letI := numOrder H₀
    letI := numBot (H := H₀) S.h
    ∃ y, (S.raw S.first).candidate S.D ↑(zero H₀) y := by
  intro S
  have e : S.raw S.first = X.pre.raw X.pre.first := by
    have a := first_eq X d
    refine a.symm.trans ?_
    have shared : Common X.pre (S₀) := R5WChart.shared d.archive.groups d.price (slots R X.names)
      (sheet R X.names X.ad X.k X.costOpen) X.pre.data (S₀).data X.costOpen X.names X.h X.F X.adm
    exact (shared.raw _ _ (X.pre.bottom _) rfl).symm
  rw [e]
  obtain ⟨y,b,_⟩ := X.chosen.2.2.2
  letI := numOrder H₀
  letI := numBot (H := H₀) S.h
  exact ⟨y,b.valid⟩

theorem stop (rem : Remaining X d) : False := by
  have f := (w₀).remaining read₀ (execute M S₀).choose_spec.1 (fun _ => rfl) rem
  obtain ⟨fr,⟨cu⟩,fin,size⟩ := registered X d
  have v := result X d
  have fields : R5WModelReview.Fields (M := M) S₁ g₀ (R5WChart.last _) X.closed :=
    ⟨v.traces,fr,cu,fun x _ => fin x,fun e x y _ _ _ => size e x y,v.main,
      f.move,f.change,f.send,v.special,f.body⟩
  exact R5WModelReview.stop (same X d).1 (stamped _ _) (R5WChart.top _) fields (candidate X d)
end
end R5WReselect.Paid
