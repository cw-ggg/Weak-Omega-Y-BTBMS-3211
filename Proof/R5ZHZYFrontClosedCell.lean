import R5ZHZYFrontSizeCell
/-! 从 R5WCrossClosedCell 移至单点初切。 -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace R5ZHZYFront.Start
open R5WCrossClosed R5WCrossStep
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze R5WCrossStep
open R5WLetterRows (Frame Store)
noncomputable section
variable {U X K L : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] [LinearOrder L]
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {x y f : Old V} {z w i j v e p : Num V}
  {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V} {key : Old V → L} {q : Ranking H}
  (F : Start R names ad keys)
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i)) (s : Strict R A d)
  (cmp : Compares H R A d key) (cost : R5WCrossSize.Priced R H q)

include src in
omit [LinearOrder L] in
theorem closed_tag (ip : InPool R d w) : (F.raw).name (numeral H w) = ⊥ := by
  have rt := src.atRoot R ip
  obtain ⟨a,r,_⟩ := ip
  apply last_label R
  intro t h load
  rcases load.2 with ⟨eq,p,rep,_⟩|⟨_,_,bad⟩
  · obtain rfl := OldInduction.old_inj H eq
    exact (none_of_closed R (src.marked a).2.1.1 (rt.bound.trans_eq r) rt.closed _ rep).elim
  exact (pack_ne bad).elim

include src pool s cmp cost

/-- 真实写入值、底名、闭表成员、同一已选项的清根比较及大小。 -/
theorem closed_cell (pick : F.pick x) (l : Load R H x z f)
    (a : Frame R z i v) (c : R5WBlocks.Closed R (R5WCrossStep.height R z i) j)
    (out : Store R H x (numeral H (R5WLetterRows.address R (R5WLetterRows.input R z i v e) j)) y) :
    let w := R5WLetterRows.address R (R5WLetterRows.input R z i v e) j
    y = numeral H w ∧ (F.raw).name y = ⊥ ∧ R5WBlocks.member H R d y ∧
      ∃ t p, u t = numeral H p ∧ Below R p w ∧ CleanLT R A (loc R w) (loc R p) ∧
        key y < key (u t) ∧ q.size y < q.size (u t) := by
  intro w
  obtain ⟨rfl,ip,t,p,eq,sub,sz⟩ := F.closed_size_cell src pool cost pick l a c out
  obtain ⟨cl,lt⟩ := same_mother pool s cmp ip eq sub
  exact ⟨rfl,F.closed_tag src ip,(inPool_iff H R d _).mp ip,t,p,eq,sub,cl,lt,sz⟩
end
end R5ZHZYFront.Start
