import R5ZHZYFrontOpenKey
/-! 从 R5WCrossSizePay 移至单点初切。 -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace R5ZHZYFront.Start
open R5WCrossSize R5WCrossStep
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze R5WCrossStep
open R5WTerminal (Chain CopyAt Inherit)
noncomputable section
variable {U X K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K]
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {x y r t f : Old V} {z w i j : Num V} {a b : O H}
variable (F : Start R names ad keys)

variable {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i))
include src pool

theorem picked_physical (pick : F.pick x) (l : Load R H x z f) :
    R5WInternal.Physical R k (R.left z) := by
  obtain ⟨i,p,e,b⟩ := F.anchor pick l
  obtain ⟨⟨j,q,_⟩,_⟩ := R5WTerminal.rooted src pool e
  rw [← b.2.2.1,q];exact (src.marked j).2.1

theorem pay_closed {q : Ranking H} (cost : Priced R H q) (pick : F.pick x)
    (l : Load R H x z f) (r : Below R z w) (c : R5WBlocks.Occurs R w) :
    InPool R d w ∧ ∃ i p, u i = numeral H p ∧ Below R p w ∧ q.size (numeral H w) < q.size (u i) := by
  obtain ⟨i,p,e,b⟩ := F.anchor pick l
  have down := Below.trans R b r
  obtain ⟨⟨j,q',_⟩,_⟩ := R5WTerminal.rooted src pool e
  refine ⟨⟨j,down.2.2.1.symm.trans q',c⟩,i,p,e,down,?_⟩
  rw [e]
  exact closed_size R names cost (m := k) (by rw [q'];exact (src.marked j).2.1) down

end
end R5ZHZYFront.Start
