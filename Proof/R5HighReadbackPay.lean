import R5HighReadbackDeep
import R5HighReadbackFlat
import R5HighReadbackSight
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 10000
namespace R5HighReadback
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches
open R5WFreeze hiding Child Step push_load zero_load inherit_slots
open R5WCrossStep (Below Valid)
open R5WTerminal (Has Chain Inherit lenAt kid Output markHigh)
noncomputable section
variable {U K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} [LinearOrder K]
  {x y r t f : Old V} {z w i j : Num V} {a b : O H}
  {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V} {A₀ : Raw (Tests V)}
  (M : R5HighRoot.Request R H A d A₀) (keys : Keys V (WithBot K))


variable {q : Old V} (posA : zero H < a)
  (moms : ∀ x, Mother H q x → (M.slice keys).selected x ∧ (M.slice keys).short a x)
  (issue : Issued H a q) (domG : Graph.OnDomain (part V) q (NatPlus.wObj H))
variable {I J : Type} [LinearOrder I] [LinearOrder J] {T : R5KProgram.BitTest (good k)}
  {ord : R5WKeys.TextOrder R H I} {parts : R5WKeys.Parts H I J}
  (full : R5WKeys.Complete R ord parts) (read : R5WKeys.Reads R parts keys)
  (scale : R5WRender.Scale R ord K) (value : ∀ x i, keys.value x i = ↑(scale.value (x,.cut i)))
  {Q : R5WHistory.Extra k} {c : Num V → Num V}
  (cert : Certified A T) (book : R5WHistory.Book R H A (R5WJoin.checks A (R5WCrossJoin.query A Q)) d c)

include posA moms full read value cert book

/-- 对一格取同一项同时支付键与全深度重量。新签发保留原母与原址。 -/
theorem paid (h : Mother H q x) (hj : j < lenAt R H x) :
    let T := (M.raw keys)
    let y := kid R H a x j
    let w := R5WBranches.index R (R5WFreeze.address R H x) j
    (T.name y = ⊥ ∧ y = numeral H w ∧ InPool R d w ∧
      ∃ i, M.key y < M.key (M.u i) ∧ M.r.size y < M.r.size (M.u i)) ∨
      (∃ i b t, Slot R H x i b ∧ T.name y = ↑b ∧ T.member y ∧ (M.slice keys).selected t ∧
        T.name t = ↑b ∧ T.key y < T.key t ∧ T.size y < T.size t) ∨ (T.name y = ↑a ∧ Fresh R H a x y) := by
  have v := moms x h
  have pos := posA
  have sight := point M keys a v pos hj
  obtain ⟨z,f,l⟩ := (liveStock M keys).loaded (present v.1)
  unfold lenAt at hj; rw [address_eq R l] at hj sight ⊢
  intro T y w
  obtain ⟨sub,eqW⟩ := move M keys v.1 l (direct R hj)
  rcases (classify M keys a v.1 l hj).2 with ⟨c,y',_⟩|⟨_,⟨st,eq⟩|⟨_,reuse⟩⟩
  · have oc := R5WReselectBody.occurs sub.2.1 (by
      rw [word,col,eqW,layer,site,R.left_pair,R.left_pair,R.right_pair];exact c)
    obtain ⟨ip,i,_,mom,down,sm⟩ := pay_closed M keys M.cost v.1 l sub oc
    obtain ⟨_,_,_,_,_,_,_,test⟩ := R5WTapes.checked M.names book M.old M.fall M.src.marked
    have strict := R5WCrossClosed.strict M.names M.src book M.old M.fall (fun i => (test i).2.2.2.2.1)
    have lt := (R5WCrossClosed.same_mother M.mem strict M.cmp ip mom down).2
    refine .inl ⟨sight.1.shut.mp ?_,y',ip,i,by rw [show y = _ from y'];exact lt,by rw [show y = _ from y'];exact sm⟩
    rw [sight.2.1,R5WRebase.atKid,address_eq R l]
    simp only [R5WRebase.childSite,R5WMixedRows.entry,R5WMixed.Shut,layer,site,R.left_pair,R.right_pair];exact c
  · exact .inr (.inr ⟨M.signed keys ⟨_,_,st,.inr ⟨pos,_,l,eq.symm⟩⟩,_,_,_,l,st,eq⟩)
  obtain ⟨b,t,q,h,i,path,sel,ld,ly,down,slot,⟨reply,rep⟩,lo,tag,live,name⟩ := reuse
  have parent : R5WHistory.Parent R (head R w) R.zero (phys R z) := by
    rw [head,word,col,show loc R w = _ from eqW,layer,site,R.left_pair,R.left_pair,R.right_pair]
    exact (direct R hj).2.2
  have phy := picked_physical M keys sel ld
  have small : T.size y < T.size t := by
    change (R5WCrossSize.rank R M.names M.r).size y < (R5WCrossSize.rank R M.names M.r).size t
    rw [R5WCrossSize.rank_at R M.names M.r ld,R5WCrossSize.rank_at R M.names M.r ly]
    exact cast_order R M.names (R5WCrossSize.below R phy down)
  refine .inr (.inl ⟨i,b,t,slot,name,member M keys live,sel,tag,?_,small⟩)
  rcases down.2.2.2 with flat|deep
  · exact flatKey M keys book scale value v.1 l path sel ld live ly sub down flat.1 parent reply rep lo
  exact deepKey M keys full read cert book v.1 l sel path ld live ly sub down deep parent reply lo

end
end R5HighReadback
