import R5WCrossSizeFirst
import R5WCrossStepPrior

/-! 在实际首切上找已选闭根，按同一次签发的原名支付重读记录。 -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace R5WCrossSize
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze R5WCrossStep
open R5WTerminal (Chain CopyAt Inherit)
noncomputable section
variable {U X K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y r t f : Old V} {z w i j : Num V} {a b : O H}
variable (m : R5WCrossStep.Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
include m first run

variable {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i))
include src pool

theorem picked_physical (pick : F.picked (view V g) F.first x) (l : Load R H x z f) :
    R5WInternal.Physical R k (R.left z) := by
  obtain ⟨i,p,e,b⟩ := R5WCrossStep.anchor m first run pick l
  obtain ⟨⟨j,q,_⟩,_⟩ := R5WTerminal.rooted src pool e
  rw [← b.2.2.1,q];exact (src.marked j).2.1

theorem pay_closed {q : Ranking H} (cost : Priced R H q) (pick : F.picked (view V g) F.first x)
    (l : Load R H x z f) (r : Below R z w) (c : R5WBlocks.Occurs R w) :
    InPool R d w ∧ ∃ i p, u i = numeral H p ∧ Below R p w ∧ q.size (numeral H w) < q.size (u i) := by
  obtain ⟨i,p,e,b⟩ := R5WCrossStep.anchor m first run pick l
  have down := Below.trans R b r
  obtain ⟨⟨j,q',_⟩,_⟩ := R5WTerminal.rooted src pool e
  refine ⟨⟨j,down.2.2.1.symm.trans q',c⟩,i,p,e,down,?_⟩
  rw [e]
  exact closed_size R names cost (m := k) (by rw [q'];exact (src.marked j).2.1) down

/-- 旧出口的两次签发给出同一原名、原表成员与严格大小，还保留键比较所需的证据。 -/
theorem pay_open {q : Ranking H} (cost : F.p = rank R names q)
    (pick : F.picked (view V g) F.first x) (l : Load R H x z f)
    (down : Below R z w) (e : Reply R (head R w) i)
    (inh : Inherit R H x (numeral H i) (numeral H w) y) :
    let Z := F.raw F.first
    Z.member y ∧ ∃ b t v h, Slot R H x i b ∧ Chain H x t ∧ F.picked (view V g) F.first t ∧
      Load R H t v h ∧ Load R H y w h ∧ Below R v w ∧ CopyAt H t (numeral H w) y ∧
      Z.name t = ↑b ∧ Z.name y = ↑b ∧ Z.size y < Z.size t := by
  obtain ⟨live,b,t,_,_,v,h,s,path,sel,_,_,_,_,lt,_,_,a,c,cp,tag,tag'⟩ :=
    open_source m first run pick l down e inh
  have phy := picked_physical m first run src pool sel a
  refine ⟨((F.bottom_mem _ y).mp live).1,b,t,v,h,s,path,sel,a,c,lt,cp,tag,tag',?_⟩
  rw [m.table];change F.p.size y < F.p.size t
  rw [cost,rank_at R names q a,rank_at R names q c]
  exact cast_order R names (below R phy lt)
end
end R5WCrossSize
