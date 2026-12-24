import R5WReselectPrice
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

abbrev setup := R5WCrossStep.setup R X.names X.ad X.k X.costOpen X.h X.F X.adm d.archive.groups d.price
local notation "S₀" => setup X d
local notation "Z₀" => d.archive.groups.source d.price
local notation "scan₀" => d.archive.groups.scan (grid M) d.price
local notation "cut₀" => R5WSelection.cut R D X.names X.P d.archive.groups (grid M) d.price
local notation "g₀" => Classical.choose (execute M S₀)

abbrev table := fun e => sheet R X.names X.ad X.k X.costOpen (cut₀ e)

theorem readable : TableData (R5WChart.events Z₀ (grid M)) (table X d) := by
  have data := R5WSelection.data R X.names X.ad X.k X.costOpen cut₀
    (R5WSelection.read R D X.names X.P _ _ d.price d.archive.paid (fun _ => rfl))
  exact (R5WCrossStep.origin R X.names X.ad).data (fun _ => X.costOpen.size) data.label data.less

def full := refill (S₀) (table X d) (readable X d)
local notation "S₁" => full X d
local notation "read₀" => readable X d
local notation "T₀" => table X d
theorem first_eq : (S₀).raw (S₀).first = T₀ (S₀).first := by
  have q : cut₀ (S₀).first = (scan₀).cut (S₀).first :=
    R5WSelection.early R D X.names X.P _ _ d.price (R5WChart.bottom _ _)
  exact congrArg (sheet R X.names X.ad X.k X.costOpen) q.symm

theorem same_cut (e : Event Z₀) (x : Old V) (m : ((S₀).base (view V g₀) e).member x) :
    cut₀ e x = (scan₀).cut e x := by
  apply R5WSelection.exact_cut R D X.names X.P _ _ d.price d.archive.paid (fun _ => rfl) rfl
  intro l
  have u := ((S₀).merge_eq (execute M S₀).choose_spec.1 _ _).mp (m.2 _ l)
  let B := X.pre
  have chosen : R5WChart.pickedAt B (execute M B).choose x := by
    unfold R5WChart.pickedAt
    have eq : B.picked (view V (execute M B).choose) (R5WChart.middle _) =
        (S₀).picked (view V g₀) (R5WChart.middle _) :=
      R5WChart.same_middle d.archive.groups d.price (slots R X.names) (sheet R X.names X.ad X.k X.costOpen)
        B.data (S₀).data X.costOpen X.names X.h X.F X.adm
    exact (congrFun eq x).symm ▸ u
  exact if_pos chosen

theorem covers : Covers S₀ g₀ T₀ := by
  refine ⟨first_eq X d,fun e x m => ?_⟩
  have q := same_cut X d e x m
  exact ⟨congrArg (R5WFreeze.label R M.toHeadData x) q.symm,congrArg (X.k.value x) q.symm⟩

local notation "w₀" => covers X d

theorem same_execute : (execute M S₁).choose = g₀ := (w₀).execute_eq read₀

theorem same : let W := view V g₀
    (S₁).run g₀ ∧ Clean V (S₁).grid.d g₀ ∧ (S₀).kept W = (S₁).kept W ∧
    (S₀).picked W = (S₁).picked W ∧ ∀ e, Agree ((S₀).actual W e) ((S₁).actual W e) := by
  obtain ⟨r,t,_⟩ := (execute M S₀).choose_spec
  exact ⟨(w₀).run read₀ r,t,rfl,funext fun e => funext fun x => propext ((w₀).picked read₀ e x),
    (w₀).actual read₀⟩

theorem rest : let T := (S₁).actual (view V g₀)
    ∀ u e, u ≤ e → ∀ x, (T e).member x → (scan₀).cut u x = (scan₀).cut e x →
      (T u).name x = (T e).name x ∧ (T u).key x = (T e).key x := by
  intro T u e l x m eq
  have b := ((w₀).actual read₀ e).mem x |>.mpr m
  have z : ((S₀).base (view V g₀) u).member x := by
    rcases l.eq_or_lt with rfl|s
    · exact b.1
    have r := (execute M S₀).choose_spec.1
    have v := ((S₀).merge_eq r u x).mp (b.1.2 u s)
    obtain ⟨_,q,rfl⟩ := (S₀).picked_bad r v
    exact (q.2.1 _).1.1
  have f : cut₀ u x = cut₀ e x := (same_cut X d u x z).trans
    (eq.trans (same_cut X d e x b.1).symm)
  exact ⟨congrArg (R5WFreeze.label R M.toHeadData x) f,congrArg (X.k.value x) f⟩

theorem registered : let W := view V g₀
    (S₁).Frozen W ∧ Nonempty (Cursors M.toHeadData ((S₁).actual W)) ∧
    (∀ x, ((S₁).raw (R5WChart.last _)).name x = ⊥) ∧
    (∀ e x y, (S₁).p.rank x ≤ (S₁).p.rank y → ((S₁).actual W e).size x ≤ ((S₁).actual W e).size y) := by
  intro W
  refine ⟨fun e x _ => R5WFreeze.support R x (cut₀ e x),
    ⟨(scan₀).cursors _ (rest X d)⟩,fun x => ?_,
    fun _ _ _ t => X.costOpen.sizeFirst _ _ t⟩
  apply R5WFreeze.last_label R (k := cut₀ (R5WChart.last _) x)
  intro z f l
  rw [R5WSelection.finish]
  exact congrArg (fun v => R5WInternal.len R (R5WBranches.head R v)) (R5WFreeze.address_eq R l)

end
end R5WReselect.Paid
