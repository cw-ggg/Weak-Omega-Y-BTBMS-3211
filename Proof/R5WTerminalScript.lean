import R5WTerminalTransfer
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
open R5WRebase (Occ limit Common SelfTable Increases scope Printed Prints Spelling rootCode paintAt)
open R5WKeys (lengthAt has sheet column rise expr)

def Supported (R : RawModel (Tests V)) (H : HeadData V) (x : Old V) (u : Num V) :=
  ∀ i < len R u, R.left (get R u i) = R.S R.one →
    ∀ j, R.right (get R u i) = R.S j → j < limit R H x → Has R H x j

structure Script (R : RawModel (Tests V)) (H : HeadData V) (x : Old V) (i f B : Num V) : Prop where
  size : ∀ k, k < len R (rootCode R H x f B) ↔ R5WInternal.add R i k < lengthAt R H x
  entry : ∀ k < len R (rootCode R H x f B),
    let u := get R (rootCode R H x f B) k
    let h := R5WInternal.add R i k
    let z := R5WFreeze.address R H x
    (∃ j, R5WHistory.Parent R (head R z) h j ∧ Has R H x j ∧ R.left u = R.S (get R f j)) ∧
      Prints R f B (limit R H x) (rise R z h) (expr R (R.right u)) ∧ Supported R H x (rise R z h)
  body : ∀ k, has R (R5WFreeze.address R H x) k →
    let t := sheet R (R5WFreeze.address R H x) k
    Prints R f B (limit R H x) t (column R (paintAt R H x f B k)) ∧ Supported R H x t

variable {score : O H → Num V} {cap : Num V}
  (v : Transfer R H x a y z) (s : Scale R H x a i cap score)
include v s

theorem printed {w t : Num V} (run : Prints R i (R.S cap) (limit R H y) w t)
    (ok : Supported R H y w) : Printed R H y score (R.S cap) w t := by
  refine ⟨run.1,fun k h => ?_⟩
  obtain ⟨c,p|p⟩ := run.2 k h
  · obtain ⟨e,j,_,id,q|q⟩ := p
    · obtain ⟨b,slot⟩ := ok k (h.trans_eq run.1.symm) e j id.symm q.1
      have r := s.value j b (v.below _ _ slot)
      have name : R5WRebase.source R H y (get R w k) = b := R5WKeys.ink_eq R ⟨j,id,slot⟩
      exact ⟨c,.inr ⟨e,.inl ⟨q.2.1,q.2.2.trans (congrArg R.S (r.1.trans (congrArg score name.symm))),
        by rw [name];exact (R5WBlocks.lt_next R).mpr r.2,by rw [name];exact old_occ slot⟩⟩⟩
    exact ⟨c,.inr ⟨e,.inr ⟨_,q.2.1,R5WRebase.ink_zero R (.inr (id ▸ (R5WBlocks.lt_next R).mpr q.1)),q.2.2⟩⟩⟩
  exact ⟨c,.inl ⟨p.1,p.2.2.1,p.2.2.2,R5WRebase.ink_zero R (.inl p.2.1)⟩⟩

theorem spelling (r : Script R H y j i (R.S cap)) : Spelling R H y j i (R.S cap) score := by
  refine ⟨r.size,?_,fun k h => printed v s (r.body k h).1 (r.body k h).2⟩
  intro k h
  obtain ⟨⟨d,p,⟨b,slot⟩,e⟩,t,c⟩ := r.entry k h
  obtain ⟨q,g,l,u⟩ := slot
  have atParent : R5WRebase.headAt R H y j k = b := by
    have a := address_eq R l
    rw [a] at p
    have nm := (label_iff R).mpr (show consult R H y (R5WInternal.add R j k) b from ⟨q,g,l,d,p,u⟩)
    rw [R5WRebase.headAt,R5WKeys.parent,nm];rfl
  dsimp only;rw [atParent]
  exact ⟨e.trans (congrArg R.S (s.value d b (v.below _ _ ⟨q,g,l,u⟩)).1),
    old_occ ⟨q,g,l,u⟩,printed v s t c⟩
end
end R5WTerminal
