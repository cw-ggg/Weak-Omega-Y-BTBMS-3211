import R5ZHZYRouteReuse
/-! 按闭列、旧票和新签发三类支付，严格键和全深度大小使用同一见证。 -/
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
include run keep issue

theorem receive (h : Mother H q x) : X.Mom W a x :=
  Plan.enrolled run.run (Plan.retained run.run keep (bottom _ X.terminal)) ⟨_,issue,h⟩

theorem outputUnique (h : Mother H q x) (hj : j < lenAt R H x) : ∃! y, Output R H a x j y := by
  have sel := (X.receive run keep issue h).1
  obtain ⟨z,f,l⟩ := X.loadAt run sel
  rw [lenAt,address_eq R l] at hj
  exact (X.classify run a sel l hj).1

include ev cmp price in
theorem paid (h : Mother H q x) (hj : j < lenAt R H x) :
    let T := X.T W X.startCut
    let y := kid R H a x j
    let w := R5WBranches.index R (R5WFreeze.address R H x) j
    (T.name y = ⊥ ∧ y = numeral H w ∧ InPool R d w ∧
      ∃ i, key y < key (u i) ∧ r.size y < r.size (u i)) ∨
      (∃ i b t, Slot R H x i b ∧ T.name y = ↑b ∧ T.member y ∧ (W X.startCut).take t ∧
        T.name t = ↑b ∧ T.key y < T.key t ∧ T.size y < T.size t) ∨ (T.name y = ↑a ∧ R5WReselectBody.Fresh R H a x y) := by
  have v := X.receive run keep issue h
  have pos := ((Plan.request run.run _ _).mp keep).1
  have sight := point X run a v pos hj
  obtain ⟨z,f,l⟩ := X.loadAt run v.1
  unfold lenAt at hj; rw [address_eq R l] at hj sight ⊢
  intro T y w
  obtain ⟨sub,eqW⟩ := move X run v.1 l (direct R hj)
  rcases (classify X run a v.1 l hj).2 with ⟨c,y',_⟩|⟨_,⟨st,eq⟩|⟨_,reuse⟩⟩
  · have oc := R5WReselectBody.occurs sub.2.1 (by
      rw [word,col,eqW,layer,site,R.left_pair,R.left_pair,R.right_pair];exact c)
    obtain ⟨i,p,mom,prev⟩ := X.anchor run v.1 l
    have down := Below.trans R prev sub
    obtain ⟨⟨j,src,_⟩,_⟩ := R5WTerminal.rooted X.src X.mem mom
    have ip : InPool R d w := ⟨j,down.2.2.1.symm.trans src,oc⟩
    have sm : r.size (numeral H w) < r.size (u i) := by
      rw [mom]
      exact R5WCrossSize.closed_size R X.names price (m := 1) (by rw [src];exact (X.src.marked j).2.1) down
    have strict := ev.closed X.src
    have lt := (R5WCrossClosed.same_mother X.mem strict cmp ip mom down).2
    refine .inl ⟨sight.1.shut.mp ?_,y',ip,i,by rw [show y = _ from y'];exact lt,by rw [show y = _ from y'];exact sm⟩
    rw [sight.2.1,R5WRebase.atKid,address_eq R l]
    simp only [R5WRebase.childSite,R5WMixedRows.entry,R5WMixed.Shut,layer,site,R.left_pair,R.right_pair];exact c
  · exact .inr (.inr ⟨X.stamped x y ⟨_,_,st,.inr ⟨pos,_,l,eq.symm⟩⟩,_,_,_,l,st,eq⟩)
  obtain ⟨b,t,q,h,i,path,sel,ld,ly,down,slot,⟨reply,rep⟩,lo,tag,live,name⟩ := reuse
  have parent : R5WHistory.Parent R (head R w) R.zero (phys R z) := by
    rw [head,word,col,show loc R w = _ from eqW,layer,site,R.left_pair,R.left_pair,R.right_pair]
    exact (direct R hj).2.2
  have phy := X.physicalAt run sel ld
  have small : T.size y < T.size t := by
    change X.cost.size y < X.cost.size t
    rw [cost,R5WCrossSize.rank_at R X.names X.p ld,R5WCrossSize.rank_at R X.names X.p ly]
    exact cast_order R X.names (R5WCrossSize.below R phy down)
  exact .inr (.inl ⟨i,b,t,slot,name,live,sel,tag,
    X.reuseKey run ev v.1 l path sel ld live ly sub down parent reply rep lo,small⟩)
end Input
end
end R5ZHZYScan
