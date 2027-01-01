import R5ZHZYRouteRow
/-! 读取孩子的名、高位和旧槽来源。 -/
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
open R5WTerminal (Transfer Place OriginSlot flag_at place_num place spelling Scale Under common_scale)
open R5WRebase (scope limit SelfTable Common)
def Mom (W : X.E → Row H) (a : O H) (x : Old V) :=
  (W X.startCut).take x ∧ (X.T W X.startCut).name x < ↑a ∧ ∀ i b, Slot R H x i b → b < a

theorem stamped (x y : Old V) (c : R5WCrossStep.Child R H a x y) :
    (X.T W X.startCut).name y = ↑a := R5WCrossStep.first_label R c (X.initial y)

include run
theorem loadAt (pick : (W X.startCut).take x) : ∃ z f, Load R H x z f := by
  obtain ⟨z,f,l,_⟩ := X.loaded run x pick; exact ⟨_,_,l⟩
theorem zero_slot (pick : (W X.startCut).take x) : ∃ i, Slot R H x i (zero H) := by
  have low : Def V {old} (fun x => ∃ i, Slot R H x i (zero H)) := by
    refine exN H ?_
    intro Y Δ π n i p
    exact slot_def R X.names (x := π) (i := i) (a := fun _ => zero H) (n.term (.inl rfl)) p (Term.const _)
  refine X.ascend run low ?_ ?_ pick
  · intro p q st _ _;exact ⟨_,(Load.slot R (R5WCrossStep.zero_load R st)).mpr (one_entry.mpr ⟨rfl,rfl⟩)⟩
  rintro b s p q h _ _ l st _ ⟨i,t⟩
  exact ⟨i,(R5WCrossStep.inherit_slots R l st).mpr (.inl t)⟩

theorem point (a : O H) (mother : X.Mom W a x) (posA : zero H < a)
    (valid : j < lenAt R H x) :
    let y := kid R H a x j
    let w := R5WBranches.index R (R5WFreeze.address R H x) j
    let T := X.T W X.startCut
    R5WRebase.Point R a T.name (markHigh R H) (loc R w) y ∧
    loc R w = R5WRebase.atKid R (R5WFreeze.address R H) x j ∧
    (∀ t, Place H y t ↔ t = numeral H w) ∧ (T.name y = ⊥ → y = numeral H w) := by
  obtain ⟨z,f,l⟩ := X.loadAt run mother.1
  unfold lenAt at valid
  rw [address_eq R l] at valid ⊢
  intro y w T
  have pick := mother.1
  have dj := direct R valid
  have move : loc R w = site R (word R z) (R5WBranches.base R z) (pos R z j) :=
    (move X run pick l dj).2
  have shut : R5WMixed.Shut R (loc R w) ↔ R5WBlocks.Closed R (word R z) (pos R z j) := by
    rw [R5WMixed.Shut,move,layer,site,R.left_pair,R.left_pair,R.right_pair]
  have h : head R w = get R (word R z) (pos R z j) := by rw [head,word,col,move,layer,site,R.left_pair,R.left_pair,R.right_pair]
  have cases := (classify X run a pick l valid).2
  have pl : ∀ t, Place H y t ↔ t = numeral H w := by
    rcases cases with ⟨_,e,_⟩|⟨_,⟨st,e⟩|⟨_,v⟩⟩
    · rw [show y = _ from e];exact place_num _ _
    · rw [show y = _ from e];exact fun _ => place (R5WCrossStep.push_load R l st)
    obtain ⟨_,_,_,_,_,_,_,_,p,_⟩ := v;exact fun _ => place p
  have bare := (flag_at (R := R) pl).symm
  have loc' : loc R w = R5WRebase.atKid R (R5WFreeze.address R H) x j := by
    unfold R5WRebase.atKid;rw [address_eq R l];exact move
  rcases cases with ⟨closed,e,no⟩|⟨opened,cases⟩
  · have tag : T.name y = ⊥ := by
      change (X.T W X.startCut).name (kid R H a x j) = ⊥
      rw [e];apply last_label R
      intro q g load
      rcases load.2 with ⟨eq',p,rep,_⟩|⟨_,_,bad⟩
      · obtain rfl := OldInduction.old_inj H eq';exact (no _ rep).elim
      exact (pack_ne bad).elim
    have f' : markHigh R H y = false := by
      apply bare.mp
      change R.right (get R (head R w) R.zero) = R.zero;rw [h]
      have bnd := layerBound X run pick l
      have phy := X.physicalAt run pick l
      exact (R5WBranches.bare R phy.1 bnd dj.2.1 dj.2.2.1).mp
        ((closed.2.resolve_left dj.2.2.1.ne').2)
    exact ⟨⟨iff_of_true (shut.mpr closed) tag,bare,fun _ => f',tag.le.trans bot_le,by simp [f']⟩,
      loc',pl,fun _ => e⟩
  have read : ∃ b : O H, T.name y = ↑b ∧ b ≤ a ∧ (markHigh R H y = true → b = a) := by
    rcases cases with ⟨st,e⟩|⟨b',reuse⟩
    · exact ⟨a,X.stamped x y ⟨_,_,st,.inr ⟨posA,_,l,e.symm⟩⟩,le_rfl,fun _ => rfl⟩
    obtain ⟨b,t,q,h,p,_,_,_,_,_,slot,_,_,_,_,eq⟩ := reuse
    have high := mother.2.2
    exact ⟨b,eq,(high _ _ slot).le,by rw [bare.mp b'];simp⟩
  obtain ⟨b,tag,lo,hi⟩ := read
  have non : T.name y ≠ ⊥ := by rw [tag];exact WithBot.coe_ne_bot
  exact ⟨⟨iff_of_false (mt shut.mp opened) non,bare,fun p => (non p).elim,by rw [tag];exact WithBot.coe_le_coe.mpr lo,
    fun t => by rw [tag,hi t]⟩,loc',pl,fun p => (non p).elim⟩

theorem transfer (mother : X.Mom W a x) (pos : zero H < a)
    (v : j < lenAt R H x) (open' : (X.T W X.startCut).name (kid R H a x j) ≠ ⊥) :
    Transfer R H x a (kid R H a x j) (scope R H x j) := by
  have pick := mother.1
  have obs := point X run a mother pos v
  obtain ⟨z,f,l⟩ := X.loadAt run pick
  unfold scope R5WRebase.atKid
  unfold lenAt at v;rw [address_eq R l] at v obs ⊢
  have zero := zero_slot X run pick
  have site := obs.2.1;unfold R5WRebase.atKid at site;rw [address_eq R l] at site
  have real : col R (R5WBranches.index R z j) < len R (word R (R5WBranches.index R z j)) := by
    simp only [col,word,site,R5WRebase.childSite,R5WMixedRows.entry,R5WPool.site,layer,R.left_pair,R.right_pair]
    exact (direct R v).2.1
  rcases (classify X run a pick l v).2 with ⟨c,_⟩|⟨_,⟨st,eq⟩|⟨_,reuse⟩⟩
  · apply False.elim;apply open';apply obs.1.shut.mp
    rw [site];simp only [R5WRebase.childSite,R5WMixedRows.entry,R5WMixed.Shut,R5WPool.site,layer,R.left_pair,R.right_pair];exact c
  · rw [eq]
    obtain ⟨i,h⟩ := zero
    refine ⟨by rw [address_eq R (R5WCrossStep.push_load R l st)];exact site,
      by rw [address_eq R (R5WCrossStep.push_load R l st)];exact real,⟨_,(R5WCrossStep.inherit_slots R l st).mpr (.inl h)⟩,?_⟩
    unfold OriginSlot R5WRebase.limit;rw [address_eq R l]; exact fun _ _ => (R5WCrossStep.inherit_slots R l st).mp
  obtain ⟨_,t,q,h,p,path,taken,ll,out,_⟩ := reuse
  obtain ⟨i,h⟩ := zero_slot X run taken
  exact ⟨by rw [address_eq R out];exact site,by rw [address_eq R out];exact real,
    ⟨_,(Load.slot R out).mpr ((Load.slot R ll).mp h)⟩,fun _ _ k =>
      .inl (X.prefix_slot run pick path ((Load.slot R ll).mpr ((Load.slot R out).mp k)))⟩
end Input
end
end R5ZHZYScan
