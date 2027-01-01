import R5ZHZYRouteTape
/-! 对每一实际开孩子恢复首切逐字记录。 -/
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
variable (ev : Evidence R H d) (cmp : Compares H R decoder d key) (price : R5WCrossSize.Priced R H r)
  (keep : (W X.terminal).keep a) (issue : Issued H a q)
open R5WTerminal (Script Cited Supported place)
include run ev
theorem script (live : (X.T W X.startCut).member x) (l : Load R H x w f)
    (val : R5WCrossStep.Valid R w) {t : Num V} (e : R.left w = d t) (nz : d t ≠ R.zero) (i cap : Num V) :
    Script R H x (X.cursor X.startCut x) i (R.S cap) := by
  obtain ⟨_,_,_,c⟩ := X.readLive live
  obtain ⟨_,_,_,st,ld,_,_⟩ := R5WCrossStep.Child.read R c
  obtain ⟨rfl,rfl⟩ := Load.unique R l ld
  have reply := st.2
  have cut := X.initial x _ _ l _ reply
  have bound := val.2.1
  obtain ⟨s,listed,atW,atRow⟩ := R5WCrossStep.visible R (e.symm ▸ X.src.inspect t) val
  rw [e] at listed
  have tape := X.tape ev (f := i) (B := R.S cap) nz listed atW bound
  have high : phys R w < len R s := by rw [atW.1];exact R5WBlocks.shift_strict R _ bound
  have simple := (X.src.simple t).simple listed high
  have row := (((X.src.inspect t).layer listed).2 _ high (base_le R _ _)).1
  have line : get R s (phys R w) = head R w := atW.2.2 _ bound
  have support (v) (c : Cited R s w v) : Supported R H x v := by
    intro k h r j e lt
    unfold R5WRebase.limit at lt;rw [address_eq R l] at lt
    exact X.earlierSlot run live l atRow simple row.2.1 lt le_rfl (c k h r j e lt)
  rw [cut]
  constructor
  · unfold R5WRebase.rootCode R5WKeys.lengthAt;rw [address_eq R l];exact tape.size
  · intro k h
    unfold R5WRebase.rootCode at h ⊢
    rw [address_eq R l] at h ⊢
    obtain ⟨⟨j,par,code⟩,paint,ok⟩ := tape.entry _ h
    refine ⟨⟨j,par,?_,code⟩,by unfold R5WRebase.limit;rw [address_eq R l];exact paint,support _ ok⟩
    let a := add R (R5WFreeze.start R w) k
    obtain ⟨v,law⟩ := (X.src.inspect t).laws (X.src.simple t) listed high (base_le R _ _) (k := a) (by rw [line];exact par.1)
    obtain rfl : v = j := first_eq R law.parent (line.symm ▸ par : Parent R (get R s (phys R w)) a j)
    have keep : R.zero < a ∨ R.right (get R (get R s (phys R w)) R.zero) ≠ R.zero := by
      rw [line];by_cases e : R.right (get R (head R w) R.zero) = R.zero
      · left;apply lt_of_lt_of_le _ (base_le R _ _)
        rw [R5WFreeze.start,if_pos e];exact (R5WBlocks.lt_next R).mpr le_rfl
      exact .inr e
    exact X.earlierSlot run live l atRow simple row.2.1 law.lower le_rfl
      ((R5WHistory.old_iff simple row le_rfl law.lower).mpr (law.root keep))
  intro k h
  unfold R5WRebase.paintAt R5WRebase.limit
  rw [address_eq R l] at h ⊢
  exact ⟨(tape.body k h).1,support _ (tape.body k h).2⟩

include keep issue in
theorem scripts : ∀ x, Mother H q x → ∀ i, i < lenAt R H x →
    let y := kid R H a x i
    (X.T W X.startCut).name y ≠ ⊥ → ∀ f b, Script R H y (X.cursor X.startCut y) f (R.S b) := by
  intro x h i lt y tag f b
  have mom := X.receive run keep issue h
  have k := Plan.retained run.run keep (bottom _ X.terminal)
  obtain ⟨z,r,l⟩ := X.loadAt run mom.1
  have obs := point X run a mom ((Plan.request run.run _ _).mp k).1 lt
  unfold lenAt at lt
  rw [address_eq R l] at lt obs
  obtain ⟨u,p⟩ := h
  have live : (X.T W X.startCut).member y := by
    rcases (classify X run a mom.1 l lt).2 with ⟨c,_⟩|⟨_,⟨st,t⟩|⟨_,reuse⟩⟩
    · apply False.elim;apply tag;apply obs.1.shut.mp
      rw [obs.2.1,R5WRebase.atKid,address_eq R l]
      simp only [R5WRebase.childSite,R5WMixedRows.entry,R5WMixed.Shut,layer,site,R.left_pair,R.right_pair];exact c
    · have dom := ((Plan.request run.run _ _).mp k).2.2
      obtain ⟨d,e,w,_⟩ := dom
      obtain rfl := issued_unique e issue
      unfold y;rw [t];have pos := ((Plan.request run.run _ _).mp k).1
      exact (X.child W ⟨_,_,st,.inr ⟨pos,_,l,rfl⟩⟩ (.inr ⟨pos,_,e,w,u,p⟩) (.inr k)).1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,v,_⟩ := reuse
    exact v
  obtain ⟨j,eq,nz⟩ := X.sourceAt run mom.1 l
  have sub := (move X run mom.1 l (direct R lt)).1
  obtain ⟨_,_,_,c⟩ := X.readLive live
  obtain ⟨_,ww,_,_,ld,_⟩ := R5WCrossStep.Child.read R c
  have place' := (obs.2.2.1 (numeral H ww)).mp ((place ld).mpr rfl)
  obtain rfl := OldInduction.old_inj H place'
  exact X.script run ev live ld sub.2.1 (sub.2.2.1.symm.trans eq) nz f b
end Input
end
end R5ZHZYScan
