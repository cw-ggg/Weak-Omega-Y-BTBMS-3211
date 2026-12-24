import R5WCrossStepPrior
import R5WLetterRowsCell
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5WCrossStep
open OneY.PairPTO.ACA R5WInternal R5WPool R5WBlocks R5WBranches R5WFreeze
open R5WLetterRows (Frame input)
noncomputable section
section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {z i v j : N}

/-- 与实体列扫描器共用地址，含任意删帽起点。 -/
theorem frame_below (h : Valid R z) (a : Frame R z i v) (d : N) (b : j < len R (height R z i)) :
    Below R z (R5WLetterRows.address R (input R z i v d) j) := by
  rw [R5WLetterRows.address_eq]
  have endpt : node R v (R.S (depth R z)) = R.pair (height R z i) R.zero := a.2.2.2.2.1
  have valid := valid_inner R h.1 ((lt_next R).mpr (zero_le R (depth R z))) a.1
    (by rw [endpt,R.right_pair]) a.2.1 (i := j) (by rw [endpt,R.left_pair];exact b)
  refine ⟨h,valid,by rw [R5WLetterRows.inside,R.left_pair],.inr ?_⟩
  change Deep R z (inner R (R.left z) (R.S (depth R z)) v j)
  have eq : depth R (inner R (R.left z) (R.S (depth R z)) v j) = R.S (depth R z) ∧
      trail R (inner R (R.left z) (R.S (depth R z)) v j) = v := by
    simp only [depth,trail,inner,R.left_pair,R.right_pair,if_neg (not_top R h.1 _)]
    exact ⟨trivial,trivial⟩
  have mid : node R v (depth R z) = R.pair (word R z) (R.pair (col R z) i) := a.2.2.2.1
  have levelEq : level R v (R.S (depth R z)) = R.S (phys R z) := a.2.2.2.2.2
  refine ⟨by rw [eq.1,lt_next],?_,?_,?_⟩
  · intro k l
    rw [tick,tick,eq.2]
    by_cases t : R.right z < len R (R.left z)
    · rw [depth,if_pos t] at l; exact ((zero_le R _).not_gt l).elim
    rw [trail,if_neg t]; exact (a.2.2.1 k l).symm
  · rw [tick,eq.2,mid,R.right_pair,R.left_pair]
    exact ⟨le_rfl,h.2.1,fun _ b p => (p.not_ge ((lt_next R).mp b)).elim⟩
  rw [R5WBranches.base,inner,loc_inner R h.1,R5WPool.bottom,site,R.left_pair,R.right_pair,levelEq,lt_next]
end

open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WChanges (Live present)
open R5WTerminal (Chain CopyAt Inherit)
open R5WLetterRows (Store)
variable {U X Y K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y r t f : Old V} {z w i j : Num V} {a b : O H}
variable (m : Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
include m first run
variable {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i)) {v e : Num V}
include src pool

theorem frame (pick : F.picked (view V g) F.first x) (l : Load R H x z f)
    (hi : i < len R (head R z)) : ∃ v, Frame R z i v := by
  have valid := (layer_of m first run src pool pick l).1
  obtain ⟨b,p,pre,line,lev⟩ := Valid.walk R valid
  refine R5WLetterRows.frame_of_walk R p ?_ line.symm lev.symm valid.2.1 hi
  intro j a
  rw [← pre j a,tick,trail]
  split
  · rename_i h; change j < depth R z at a; rw [depth,if_pos h] at a
    exact ((zero_le R _).not_gt a).elim
  rfl

/-- 从扫描器实际格和旧回复推出原址、同名、原母、首切成员与已选来源。 -/
theorem stored (pick : F.picked (view V g) F.first x) (l : Load R H x z f)
    (hi : i < len R (head R z)) (a : Frame R z i v) {p : Num V}
    (hj : j < R5WLetterRows.count R (input R z i v e))
    (reply : Reply R (get R (height R z i) (R5WLetterRows.pos R (input R z i v e) j)) p)
    (lt : p < phys R z)
    (out : Store R H x (numeral H (R5WLetterRows.child R (input R z i v e) j)) y) :
    let w := R5WLetterRows.child R (input R z i v e) j
    Live F g y ∧ (F.raw F.first).member y ∧ ¬ (R5WFreeze.origin R names ad).stock y ∧
    ∃ b t r q h, Slot R H x p b ∧ Chain H x t ∧ F.picked (view V g) F.first t ∧
      (origin R names ad).request F g b r ∧ Below R q w ∧ Child R H b r t ∧ Child R H b r y ∧
      Load R H t q h ∧ Load R H y w h ∧ CopyAt H t (numeral H w) y ∧
      (F.raw F.first).name t = ↑b ∧ (F.raw F.first).name y = ↑b := by
  intro w
  have val := (layer_of m first run src pool pick l).1
  have bnd := (R5WLetterRows.atRoot R hj).2.1
  have down : Below R z w := frame_below R val a e bnd
  have locEq : loc R w = site R (height R z i) (R.S (phys R z))
      (R5WLetterRows.pos R (input R z i v e) j) := Frame.loc R a val.1 _ _
  have q : Reply R (head R w) p := by
    rw [head,word,col,locEq,layer,site,R.left_pair,R.left_pair,R.right_pair];exact reply
  have early := old_slot m first run src pool pick l hi bnd reply lt
  have inh := (R5WLetterRows.store_open R (fun i j => exactSlot m first run i j pick) q early).mp out
  obtain ⟨live,b,t,r,u,q',h,slot,chain,sel,req,rfl,_,_,sub,rest⟩ := open_source m first run pick l down q inh
  have low : phys R u < R5WBranches.base R w := by
    rw [R5WBranches.base,locEq,R5WPool.bottom,site,R.left_pair,R.right_pair,R5WBlocks.lt_next];exact lt.le
  exact ⟨live,((F.bottom_mem _ y).mp live).1,no_old_stock R names ad q low rest.2.2.2.1,
    b,t,r,q',h,slot,chain,sel,req,sub,rest⟩
end
end R5WCrossStep
