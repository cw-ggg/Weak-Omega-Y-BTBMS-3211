import R5WCrossOpenRead
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WCrossOpen
open OneY.PairPTO.ACA R5WInternal R5WBlocks R5WPool R5WBranches R5WFreeze R5WCrossStep
open R5WHistory (Attached Listed Reaches Correct once Simple Parent)
noncomputable section
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WTerminal (Chain)
variable {U X K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y r t f h : Old V} {z w i j s q : Num V} {a b : O H}
variable (m : R5WCrossStep.Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
include m first run
variable {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i))
open R5WTerminal (Scale OriginSlot Under)
open R5WChanges (present)
open R5WRebase (limit)
open Classical

theorem zero_slot (pick : F.picked (view V g) F.first x) : ∃ i, Slot R H x i (zero H) := by
  have low : Def V {old} (fun x => ∃ i, Slot R H x i (zero H)) := by
    refine exN H ?_
    intro Y Δ π n i p
    exact slot_def R names (x := π) (i := i) (a := fun _ => zero H) (n.term (.inl rfl)) p (Term.const _)
  refine R5WCrossStep.ascend m first run low ?_ ?_ pick
  · intro p q st _ _;exact ⟨_,(Load.slot R (R5WCrossStep.zero_load R st)).mpr (one_entry.mpr ⟨rfl,rfl⟩)⟩
  rintro b s p q h _ _ l st _ ⟨i,t⟩
  exact ⟨i,(R5WCrossStep.inherit_slots R l st).mpr (.inl t)⟩

theorem under (pick : F.picked (view V g) F.first x) : ∃ a, Under R H x a := by
  obtain ⟨b,r,_,v,w,step,t⟩ := R5WCrossStep.readLive m first (present run pick)
  refine ⟨HeadClock.next H b,?_⟩
  intro i a h
  apply (HeadClock.lt_next_iff H _ _).mpr
  rcases t with ⟨rfl,_,rfl⟩|⟨_,_,l,rfl⟩
  · exact (one_entry.mp ((Load.slot R (R5WCrossStep.zero_load R step)).mp h)).2.le
  rcases (R5WCrossStep.inherit_slots R l step).mp h with e|e
  · have high := (R5WCrossStep.inherit_slots R (a := b) l step).mpr (.inr ⟨rfl,rfl⟩)
    exact (R5WCrossStep.slot_lt m first run pick (l.1 _ _ ((Load.slot R l).mp e)).1 h high).le
  exact e.2.le

/-- 将发送者日志读入覆盖孩子的恒等表。保序性只在真实槽上使用。 -/
theorem scale (pick : F.picked (view V g) F.first x) (hx : Under R H x a)
    (le : limit R H x ≤ w) (table : ∀ j ≤ w, get R i j = j) :
    ∃ r, Scale R H x a i w r := by
  have less (k b j c) (v : OriginSlot R H x a k b) (w : OriginSlot R H x a j c) (lt : k < j) : b < c := by
    rcases v with v|⟨rfl,rfl⟩ <;> rcases w with w|⟨rfl,rfl⟩
    · exact R5WCrossStep.slot_lt m first run pick lt v w
    · exact hx k b v
    · exact (lt.asymm (R5WTerminal.slot_lt w)).elim
    exact lt.false.elim
  have unique (k b c) (v : OriginSlot R H x a k b) (w : OriginSlot R H x a k c) : b = c := by
    rcases v with v|⟨rfl,rfl⟩ <;> rcases w with w|⟨eq,rfl⟩
    · exact R5WFreeze.single R v w
    · exact ((R5WTerminal.slot_lt v).ne eq).elim
    · exact (R5WTerminal.slot_lt w).false.elim
    rfl
  let r := fun b => if h : ∃ k, OriginSlot R H x a k b then h.choose else R.S (limit R H x)
  have eq (k b) (v : OriginSlot R H x a k b) : r b = k := by
    have h : ∃ j, OriginSlot R H x a j b := ⟨k,v⟩
    rw [show r b = _ from dif_pos h]
    exact le_antisymm (le_of_not_gt fun t => (less _ _ _ _ v h.choose_spec t).false)
      (le_of_not_gt fun t => (less _ _ _ _ h.choose_spec v t).false)
  have bound (k b) (v : OriginSlot R H x a k b) : k ≤ limit R H x := v.elim (fun q => (R5WTerminal.slot_lt q).le) (fun q => q.1.le)
  refine ⟨r,fun k b v => by rw [eq _ _ v];exact ⟨table k ((bound _ _ v).trans le),(bound _ _ v).trans le⟩,?_⟩
  intro k b v c t
  rw [eq _ _ v]; unfold r;split
  · rename_i h
    exact lt_of_not_ge fun w => w.eq_or_lt.elim
      (fun e => t.ne (unique k _ _ v (e ▸ h.choose_spec))) (fun u => t.asymm (less _ _ _ _ h.choose_spec v u))
  exact (R5WBlocks.lt_next R).mpr (bound _ _ v)
end
end R5WCrossOpen
