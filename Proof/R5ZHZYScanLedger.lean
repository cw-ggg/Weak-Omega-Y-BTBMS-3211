import R5ZHZYScanLive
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
open R5WCrossStep (Child Step Below Valid below_pr zero_load push_load inherit_slots visible)
open R5WTerminal (Has)
open R5WChanges (phys_def)
open R5WHistory (Reaches Prior Inspect Simple OnceEdge once Prior old_iff FirstEdge)
variable (X : Input H R d u m b) {W : X.E → Row H} (v : X.Done W)
  {x y f : Old V} {z i j : Num V} {a : O H}

open R5WChanges (Copy Ledger copy_def used lookup here)
open R5WReselectSend (Record record_def)
include v
/-- 从同一首切中保留目标槽且此前日志一致的最短记录读出该槽的签发母。 -/
theorem locate (pick : (W X.startCut).take x) {f : Old V} (l : Load R H x z f)
    (slot : Slot R H x i a) (pos : zero H < a) : ∃ r, Record R H x z i r ∧ R5WChanges.Ticket H a r := by
  let J := fun y => (R5WFreeze.address R H y = z ∨ R5WCrossStep.Below R (R5WFreeze.address R H y) z) ∧
    Slot R H y i a ∧ Copy R H x y i
  have read : Def V {old} J := by
    have t : Term {old} (old (V := V)) := .inl rfl
    refine Def.and ?_ ((slot_def R X.names (x := id) (i := fun _ => i) (a := fun _ => a) t (Term.const _)
      (Term.const _)).and (copy_def R X.names x (q := id) (t := fun _ => i) t (Term.const _)))
    refine (address_read R X.names).bind (numbers H) (S := fun y => y.2 = z ∨ R5WCrossStep.Below R y.2 z) ?_
    have e := R5WFreeze.test_def R X.names ((Raw.PR.id.left.eq Raw.PR.id.right).or R5WCrossStep.below_pr)
      (z := Prod.snd) (y := fun _ => z) (Γ := up {old (V := V)} nat) (Term.snd _ _) (Term.const _)
    simpa only [R.left_pair,R.right_pair] using e
  obtain ⟨y,w,h,ly,load,⟨eq,hit,cp⟩,mn⟩ := X.shortest v (Plan.present v.run pick) l read
    ⟨.inl (address_eq R l),slot,fun _ _ _ => Iff.rfl⟩
  rw [address_eq R load] at eq
  obtain ⟨b,s,hq,p,q,step,c⟩ := X.readLive ly
  rcases c with ⟨rfl,_,rfl⟩|⟨hi,t,sl,rfl⟩
  · exact (pos.ne' (one_entry.mp ((Load.slot R (R5WCrossStep.zero_load R step)).mp hit)).2).elim
  have old := X.chosen v hi hq
  obtain ⟨_,u,pay,_,k,entry⟩ := hq.1.resolve_left fun v => hi.ne' v.1
  obtain rfl := (Load.unique R (R5WCrossStep.push_load R sl step) load).1
  have down : R5WCrossStep.Below R p z := eq.elim (fun e => e ▸ step.1) (R5WCrossStep.Below.trans R step.1)
  have prev (j) (e : j < phys R p) (c) : Slot R H s j c ↔
      Slot R H (pack H b s q (put H t (phys R p) b)) j c := by
    rw [R5WCrossStep.inherit_slots R sl step,or_iff_left]; exact fun w => e.ne w.1
  rcases (R5WCrossStep.inherit_slots R sl step).mp hit with inherited|⟨rfl,rfl⟩
  · have lt := (sl.1 _ _ ((Load.slot R sl).mp inherited)).1
    exact (mn _ _ _ (Plan.present v.run old.1) sl ⟨.inr (by rw [address_eq R sl];exact down),inherited,
      fun j h b => (prev _ (h.trans lt) b).trans (cp j h b)⟩ (R5WCrossStep.Below.lt R step.1)).elim
  exact ⟨s,⟨_,_,sl,down,rfl,fun j h b => (prev _ h b).trans (cp j h b)⟩,u,pay,k,entry⟩

def ledger (v : X.Done W) (pick : (W X.startCut).take x) {f : Old V} (l : Load R H x z f) : Ledger R H where
  rel := Record R H x z
  read := record_def R X.names _ _
  name := lookup R H x
  used := used R H x
  strict := X.ordered v pick
  ticket := by
    rintro i b pos (zero|⟨a,j,eq,h⟩) name
    · rw [zero,R5WChanges.none] at name;exact (WithBot.bot_ne_coe name).elim
    obtain rfl := R.succ_injective eq
    obtain rfl := WithBot.coe_eq_coe.mp ((here R h).symm.trans name)
    exact X.locate v pick l h pos
end Input
end
end R5ZHZYScan
