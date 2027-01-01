import R5ZHZYFrontStepPrior
/-! 从 R5WCrossStepFrame 移至单点初切。 -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace R5ZHZYFront.Start
open R5WCrossStep
open OneY.PairPTO.ACA R5WInternal R5WPool R5WBlocks R5WBranches R5WFreeze
open R5WLetterRows (Frame input)
noncomputable section
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WChanges (Live present)
open R5WTerminal (Chain CopyAt Inherit)
open R5WLetterRows (Store)
variable {U X Y K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K]
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {x y r t f : Old V} {z w i j : Num V} {a b : O H}
variable (F : Start R names ad keys)
variable {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i)) {v e : Num V}
include src pool

theorem frame (pick : F.pick x) (l : Load R H x z f)
    (hi : i < len R (head R z)) : ∃ v, Frame R z i v := by
  have valid := (F.layer_of src pool pick l).1
  obtain ⟨b,p,pre,line,lev⟩ := Valid.walk R valid
  refine R5WLetterRows.frame_of_walk R p ?_ line.symm lev.symm valid.2.1 hi
  intro j a
  rw [← pre j a,R5WCrossStep.tick,trail]
  split
  · rename_i h; change j < depth R z at a; rw [depth,if_pos h] at a
    exact ((zero_le R _).not_gt a).elim
  rfl

/-- 从扫描器实际格和旧回复推出原址、同名、原母、首切成员与已选来源。 -/
theorem stored (pick : F.pick x) (l : Load R H x z f)
    (hi : i < len R (head R z)) (a : Frame R z i v) {p : Num V}
    (hj : j < R5WLetterRows.count R (input R z i v e))
    (reply : Reply R (get R (R5WCrossStep.height R z i) (R5WLetterRows.pos R (input R z i v e) j)) p)
    (lt : p < phys R z)
    (out : Store R H x (numeral H (R5WLetterRows.child R (input R z i v e) j)) y) :
    let w := R5WLetterRows.child R (input R z i v e) j
    F.live y ∧ (F.raw).member y ∧ ¬ (R5WFreeze.origin R names ad).stock y ∧
    ∃ b t r q h, Slot R H x p b ∧ Chain H x t ∧ F.pick t ∧
      F.req b r ∧ Below R q w ∧ R5WCrossStep.Child R H b r t ∧ R5WCrossStep.Child R H b r y ∧
      Load R H t q h ∧ Load R H y w h ∧ CopyAt H t (numeral H w) y ∧
      (F.raw).name t = ↑b ∧ (F.raw).name y = ↑b := by
  intro w
  have val := (F.layer_of src pool pick l).1
  have bnd := (R5WLetterRows.atRoot R hj).2.1
  have down : Below R z w := frame_below R val a e bnd
  have locEq : loc R w = site R (R5WCrossStep.height R z i) (R.S (phys R z))
      (R5WLetterRows.pos R (input R z i v e) j) := Frame.loc R a val.1 _ _
  have q : Reply R (head R w) p := by
    rw [head,word,col,locEq,layer,site,R.left_pair,R.left_pair,R.right_pair];exact reply
  have early := F.old_slot src pool pick l hi bnd reply lt
  have inh := (R5WLetterRows.store_open R (fun i j => F.exactSlot i j pick) q early).mp out
  obtain ⟨live,b,t,r,u,q',h,slot,chain,sel,req,rfl,_,_,sub,rest⟩ := F.open_source pick l down q inh
  have low : phys R u < R5WBranches.base R w := by
    rw [R5WBranches.base,locEq,R5WPool.bottom,site,R.left_pair,R.right_pair,R5WBlocks.lt_next];exact lt.le
  exact ⟨live,live.1.1 rfl,R5WCrossStep.no_old_stock R names ad q low rest.2.2.2.1,
    b,t,r,q',h,slot,chain,sel,req,sub,rest⟩
end
end R5ZHZYFront.Start
