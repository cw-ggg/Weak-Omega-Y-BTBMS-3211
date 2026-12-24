import R5WChangesRename
import R5WTerminalQuery
import R5WTerminalBody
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
open R5WHistory (Reaches Correct reply)
include m first run

theorem path (pick : F.picked (view V g) F.first x) (chain : Chain H x t)
    {h : Old V} (p : Load R H t w h) (l : Load R H x z f)
    {Q T : Num V} (ok : Correct R Q T) (lo : phys R w < T) (hi : phys R z < T)
    (replyAt : ∀ r, R5WChanges.same R w r → phys R r < T → col R r < len R (word R r) →
      ∀ i, Reply R (head R r) i → reply R Q (phys R r) = R.S i) :
    Reaches R Q (phys R z) (phys R w) := by
  let J := fun y => let v := R5WFreeze.address R H y
                    R5WChanges.same R w v ∧ (phys R v < T → Reaches R Q (phys R v) (phys R w))
  have d : Def V {old} J := by
    refine (address_read R names).bind (numbers H) (S := fun y => R5WChanges.same R w y.2 ∧
      (phys R y.2 < T → Reaches R Q (phys R y.2) (phys R w))) ?_
    have a := Raw.PR.id.left.left
    have b := Raw.PR.id.right
    have c := loc_pr.comp a.left
    have e := loc_pr.comp b
    have i := Raw.PR.id.left.right
    have o := ((c.left.left.eq e.left.left).and (c.left.right.eq e.left.right)).and
      (((phys_pr.comp b).lt i).imp (R5WHistory.reaches_pr a.right (phys_pr.comp b) (phys_pr.comp a.left)))
    have t' := R5WFreeze.test_def R names o (z := fun _ => R.pair (R.pair w Q) T) (y := Prod.snd)
      (Γ := up {old (V := V)} nat) (Term.const _) (Term.snd _ _)
    simpa only [R.left_pair,R.right_pair] using t'
  suffices j : J x by unfold J at j;rw [address_eq R l] at j;exact j.2 hi
  refine along m first run d ?_ ?_ pick chain
  · intro _;unfold J;rw [address_eq R p];exact ⟨⟨rfl,rfl⟩,fun _ => (ok _ lo _ lo).mpr (.inl rfl)⟩
  intro b s v r a _ load st e
  unfold J at e ⊢
  rw [address_eq R load] at e
  rw [address_eq R (push_load R load st)]
  have same : R5WChanges.same R w r := ⟨e.1.1.trans (same_step st).1,e.1.2.trans (same_step st).2⟩
  refine ⟨same,fun rT => (ok _ rT _ lo).mpr (.inr ⟨_,Step.lt R st,?_,e.2 ((Step.lt R st).trans rT)⟩)⟩
  exact replyAt r same rT (by rw [← (same_step st).1];exact st.2.1) _ st.2.2.2.2

omit m first run
open R5WHistory (Listed Attached)

def Runs (R : RawModel (Tests V)) (F : Setup C H n K (O H)) (g : U) (d : Num V → Num V) :=
  ∀ b t y r z w p h x v f, F.picked (view V g) F.first x → Load R H x v f → Chain H x t →
    Direct R v (col R w) → F.picked (view V g) F.first t → Load R H t z h →
    Step R p z → Step R p w → col R z < col R w → Child R H b r t → Child R H b r y →
    CopyAt H t (numeral H w) y → Live F g y →
    ∀ i s, Listed R (d i) (R5WBranches.base R w) s → Attached R s (R5WBranches.base R w) (word R w) s →
      R.right (get R (head R w) R.zero) = R.zero →
      ∃ c : R5WChanges.Render R H K y (phys R w),
        (let left := R5WChanges.child R s (phys R w) R.zero
         let right := R5WChanges.raised R s (phys R w) R.zero (phys R z)
         (∀ j ≤ R5WChanges.mother R s (phys R w) R.zero (phys R z),
           R5WHistory.Shift R (R.S (phys R z)) (R5WHistory.diff R (R.pair (phys R w) (phys R z))) j) →
         c.valid left ∧ c.key left = (First F g).key y ∧ c.valid right ∧ c.key right = (First F g).key t)

include m first run src pool

theorem oldPrice (full : ∀ i, R5WChanges.Full R (d i)) (check : ∀ i, R5WChanges.Check R A (d i))
    (queries : ∀ i, BareQuery R (d i)) (reads : Runs R F g d) : OldPrice R F g := by
  intro b t y r z w p h x v f pick l chain dj bare chosen lt st step smaller cp cy copy live
  have same := same_step st
  have same' := same_step step
  have zw : R5WChanges.same R z w := ⟨same.1.symm.trans same'.1,same.2.symm.trans same'.2⟩
  have zv := (along_place m first run src pool pick chain lt l R.zero).2.1
  have vw : R5WChanges.same R v w := ⟨zv.1.symm.trans zw.1,zv.2.symm.trans zw.2⟩
  have small : phys R z < phys R w := by
    unfold phys R5WPool.number;rw [show R5WPool.bottom R _ = _ from zw.2];exact R5WBlocks.shift_strict R _ smaller
  have early : phys R v < phys R w := by
    unfold phys R5WPool.number;rw [show R5WPool.bottom R _ = _ from vw.2];exact R5WBlocks.shift_strict R _ dj.1
  have ly := load_copy lt copy small (fun _ e => (reply_unique R st.2.2.2.2 e) ▸ step.2.2.2.2)
  obtain ⟨bound,i,s,ls,a⟩ := R5WChanges.layer_of m first run src pool live ly
  have limit : phys R w < len R s := by rw [a.1];exact R5WBlocks.shift_strict R _ bound
  have atW : get R s (phys R w) = head R w := a.2.2 _ bound
  have par : R5WHistory.Parent R (get R s (phys R w)) R.zero (phys R v) := by
    rw [atW,head,← vw.1]; exact dj.2.2
  let Q := R5WChanges.query R s (phys R w) R.zero
  have eq (q) (u : R5WChanges.same R z q) (v : phys R q < phys R w) (c : col R q < len R (word R q))
      (p) (e : Reply R (head R q) p) : reply R Q (phys R q) = R.S p := by
    have zq : R5WChanges.same R q w := ⟨u.1.symm.trans zw.1,u.2.symm.trans zw.2⟩
    have atQ : get R s (phys R q) = head R q := by
      unfold phys R5WPool.number head
      rw [show R5WPool.bottom R _ = _ from zq.2,zq.1];exact a.2.2 _ (zq.1 ▸ c)
    unfold Q;rw [bare_reply R (queries i) ls limit par.1 (by rw [atW];exact bare) v,
      ((src.simple i).simple ls limit).once v.le,rep_iff,atQ]; exact e
  have reach := path m first run pick chain lt l ((full i).atRow ls limit par) small early eq
  have ans : R5WHistory.Answer R (get R s (phys R w)) R.one (reply R Q (phys R z)) := by
    have p' := step.2.2.2.2.resolve_right fun u => u.1 bare
    rw [atW,eq z ⟨rfl,rfl⟩ small (by rw [← same.1];exact st.2.1) _ st.2.2.2.2]
    exact .inl ⟨p'.2.1,p'.2.2.symm⟩
  obtain ⟨sh,left,right,lt'⟩ := R5WChanges.Check.read R A (check i) ls limit (base_le R _ _) par early
    small (by rw [← zw.2];exact base_le R _ _) reach ans
  obtain ⟨c,r'⟩ := reads b t y r z w p h x v f pick l chain dj chosen lt st step smaller cp cy copy live i s ls a bare
  obtain ⟨u,j,v',k⟩ := r' sh
  rw [← j,← k]
  exact c.compare A names (R5WChanges.book m first run live ly).strict u v' left right lt'
end
end R5WTerminal
