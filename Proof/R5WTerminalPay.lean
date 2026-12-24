import R5WTerminalSight
import R5WChangesCut
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WTerminal
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze
open R5WChanges (Live present shortest same_step earlier_head)
noncomputable section
variable {U X Y K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y r t f : Old V} {z w i j : Num V} {a b : O H}
variable {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  (m : Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i))
variable {L : Type} [LinearOrder L] {key : Old V → L} {p : Ranking H}
  (cmp : Compares H R A d key) (cost : Priced H R p)
include m first run src pool cmp cost in

theorem pay_closed (pick : F.picked (view V g) F.first x) (l : Load R H x z f)
    (dj : Direct R z j) (c : R5WBlocks.Closed R (word R z) j) :
    let w := replace R z j
    InPool R d w ∧ ∃ i, key (numeral H w) < key (u i) ∧ p.size (numeral H w) < p.size (u i) := by
  obtain ⟨i,v,e,t⟩ := anchor m first run src pool pick l
  obtain ⟨⟨n,eq,occ⟩,root⟩ := rooted src pool e
  have same := anchor_same t root
  have r := (root.move _ t.2.1).2.2.2 j
  rw [t.2.2.1] at r
  have seen := root.listed
  rw [eq] at seen
  have seen' := seen
  rw [same.1,same.2] at seen'
  have bound : j < len R (word R v) := by rw [same.1];exact dj.2.1
  have cv : R5WBlocks.Closed R (word R v) j := by rw [same.1];exact c
  have smaller := t.1.trans dj.1
  have inside' := inside R smaller bound (join R t.1 same t.2.2.2
    (span R seen' (src.inspect n) (src.simple n) dj.1 dj.2.1 dj.2.2))
  have siteEq : loc R v = site R (word R v) (R5WBranches.base R v) (col R v) := by
    unfold site word R5WBranches.base col layer R5WPool.bottom; rw [R.pair_unpair,R.pair_unpair]
  obtain ⟨id',loc',mem,_⟩ := root.move _ bound
  have pool' : InPool R d (replace R v j) := ⟨n,id'.trans eq,mem cv⟩
  dsimp only;rw [r]
  refine ⟨pool',i,?_⟩
  rw [e,cmp _ _ pool' ⟨n,eq,occ⟩,(cost _).1,(cost _).1,loc',siteEq]
  refine ⟨src.check n _ (root.bound.trans_eq eq) _ (root.low.trans_eq eq) seen _ root.closed.1 root.closed
    j bound cv smaller (.inr ?_),cast_order R names (charge_strict R _ smaller bound)⟩
  obtain ⟨k,h,u',a⟩ := inside'
  exact ⟨k,h,u',by rw [← siteEq];exact a⟩

include m in
theorem pay_size {q : Ranking H} (price : F.p = rank R names q) (l : Load R H t z f)
    (st : Step R i z) (lt : col R z < col R w) (step : Step R i w)
    (cp : CopyAt H t (numeral H w) y) : (F.raw F.first).size y < (F.raw F.first).size t := by
  have eq := (same_step st).2.symm.trans (same_step step).2
  have smaller : phys R z < phys R w := by
    unfold phys R5WPool.number;rw [show R5WPool.bottom R _ = _ from eq];exact R5WBlocks.shift_strict R _ lt
  have a := load_copy l cp smaller (fun _ e => (reply_unique R st.2.2.2.2 e) ▸ step.2.2.2.2)
  rw [m.table];change F.p.size y < F.p.size t
  rw [price,rank_at R names q a,rank_at R names q l]
  exact cast_order R names (R5WChanges.actual_charge ⟨(same_step st).1.symm.trans (same_step step).1,eq⟩
    smaller (by rw [← (same_step step).1]; exact step.2.1))
end
end R5WTerminal
