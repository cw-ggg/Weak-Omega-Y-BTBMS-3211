import R5WReselectBodyDeep
import R5WReselectBodyFlat
import R5WReselectBodyScale
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WReselectBody
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze
open R5WChanges (Live present)
open R5WCrossStep (Below Valid loaded)
open R5WTerminal (Has First Chain Inherit lenAt kid Output markHigh receive)
noncomputable section
variable {U X Y K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n (WithBot K) (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V (WithBot K)}
  {g : U} {x y r t f : Old V} {z w i j : Num V} {a b : O H}
variable {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  (m : R5WCrossStep.Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i))
variable {L : Type} [LinearOrder L] {key : Old V → L} {p p' : Ranking H} {e : R5WChart.Event P} {q : Old V}
  (cmp : Compares H R A d key) (price : R5WCrossSize.Priced R H p) (cost : F.p = R5WCrossSize.rank R names p')
  (keep : F.kept (view V g) a e) (issue : Issued H a q)

variable {I J : Type} [LinearOrder I] [LinearOrder J] {T : R5KProgram.BitTest (good k)}
  {ord : R5WKeys.TextOrder R H I} {parts : R5WKeys.Parts H I J}
  (full : R5WKeys.Complete R ord parts) (read : R5WKeys.Reads R parts keys)
  (scale : R5WRender.Scale R ord K) (value : ∀ x i, keys.value x i = ↑(scale.value (x,.cut i)))
  {Q : R5WHistory.Extra k} {c : Num V → Num V}
  (cert : Certified A T) (book : R5WHistory.Book R H A (R5WJoin.checks A (R5WCrossJoin.query A Q)) d c)
  (old : Admissible H (OldInduction.old H ∘ d)) (fall : ∀ i j, i < j → Earlier R (d j) (d i))

include m first run src pool cmp price cost keep issue full read value cert book old fall

/-- 对一格取同一项同时支付键与全深度重量。新签发保留原母与原址。 -/
theorem paid (h : Mother H q x) (hj : j < lenAt R H x) :
    let T := F.actual (view V g) F.first
    let y := kid R H a x j
    let w := R5WBranches.index R (R5WFreeze.address R H x) j
    (T.name y = ⊥ ∧ y = numeral H w ∧ InPool R d w ∧
      ∃ i, key y < key (u i) ∧ p.size y < p.size (u i)) ∨
      (∃ i b t, Slot R H x i b ∧ T.name y = ↑b ∧ T.member y ∧ F.picked (view V g) F.first t ∧
        T.name t = ↑b ∧ T.key y < T.key t ∧ T.size y < T.size t) ∨ (T.name y = ↑a ∧ Fresh R H a x y) := by
  have v := receive run keep issue h
  have pos := ((F.request run _ _).mp keep).1
  have sight := point m first run src pool a v pos hj
  obtain ⟨z,f,l⟩ := loaded m first (present run v.1)
  unfold lenAt at hj; rw [address_eq R l] at hj sight ⊢
  intro T y w
  obtain ⟨sub,eqW⟩ := move m first run src pool v.1 l (direct R hj)
  rcases (classify m first run src pool a v.1 l hj).2 with ⟨c,y',_⟩|⟨_,⟨st,eq⟩|⟨_,reuse⟩⟩
  · have oc := occurs sub.2.1 (by
      rw [word,col,eqW,layer,site,R.left_pair,R.left_pair,R.right_pair];exact c)
    obtain ⟨ip,i,_,mom,down,sm⟩ := R5WCrossSize.pay_closed m first run src pool price v.1 l sub oc
    obtain ⟨_,_,_,_,_,_,_,test⟩ := R5WTapes.checked names book old fall src.marked
    have strict := R5WCrossClosed.strict names src book old fall (fun i => (test i).2.2.2.2.1)
    have lt := (R5WCrossClosed.same_mother pool strict cmp ip mom down).2
    refine .inl ⟨sight.1.shut.mp ?_,y',ip,i,by rw [show y = _ from y'];exact lt,by rw [show y = _ from y'];exact sm⟩
    rw [sight.2.1,R5WRebase.atKid,address_eq R l]
    simp only [R5WRebase.childSite,R5WMixedRows.entry,R5WMixed.Shut,layer,site,R.left_pair,R.right_pair];exact c
  · exact .inr (.inr ⟨R5WCrossStep.signed m first _ x y ⟨_,_,st,.inr ⟨pos,_,l,eq.symm⟩⟩,_,_,_,l,st,eq⟩)
  obtain ⟨b,t,q,h,i,path,sel,ld,ly,down,slot,⟨reply,rep⟩,lo,tag,live,name⟩ := reuse
  have parent : R5WHistory.Parent R (head R w) R.zero (phys R z) := by
    rw [head,word,col,show loc R w = _ from eqW,layer,site,R.left_pair,R.left_pair,R.right_pair]
    exact (direct R hj).2.2
  have phy := R5WCrossSize.picked_physical m first run src pool sel ld
  have small : T.size y < T.size t := by
    change (F.raw F.first).size y < (F.raw F.first).size t
    rw [m.table];change F.p.size y < F.p.size t
    rw [cost,R5WCrossSize.rank_at R names p' ld,R5WCrossSize.rank_at R names p' ly]
    exact cast_order R names (R5WCrossSize.below R phy down)
  refine .inr (.inl ⟨i,b,t,slot,name,live,sel,tag,?_,small⟩)
  rcases down.2.2.2 with flat|deep
  · exact flatKey m first run src pool book old fall scale value v.1 l path sel ld live ly sub down flat.1 parent reply rep lo
  exact deepKey m first run src pool full read cert book old fall v.1 l sel path ld live ly sub down deep parent reply lo
end
end R5WReselectBody
