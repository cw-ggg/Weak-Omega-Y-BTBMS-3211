import R5WCrossClosedBook
import R5WCrossSizeCell

/-! 在大小证明所给的同一闭母上读取严格清根比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace R5WCrossClosed
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze R5WCrossStep
open R5WLetterRows (Frame Store)
noncomputable section
variable {U X K L : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] [LinearOrder L] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y f : Old V} {z w i j v e p : Num V}
  {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V} {key : Old V → L} {q : Ranking H}
  (m : R5WCrossStep.Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i)) (s : Strict R A d)
  (cmp : Compares H R A d key) (cost : R5WCrossSize.Priced R H q)

include m src in
omit [LinearOrder L] in
theorem closed_tag (ip : InPool R d w) : (F.raw F.first).name (numeral H w) = ⊥ := by
  have rt := src.atRoot R ip
  obtain ⟨a,r,_⟩ := ip
  rw [m.table]
  apply last_label R
  intro t h load
  rcases load.2 with ⟨eq,p,rep,_⟩|⟨_,_,bad⟩
  · obtain rfl := OldInduction.old_inj H eq
    exact (none_of_closed R (src.marked a).2.1.1 (rt.bound.trans_eq r) rt.closed _ rep).elim
  exact (pack_ne bad).elim

include pool s cmp in
omit [LinearOrder K] in
/-- 对任意给定的闭母成立，不重新选择。 -/
theorem same_mother (ip : InPool R d w) (eq : u i = numeral H p) (sub : Below R p w) :
    CleanLT R A (loc R w) (loc R p) ∧ key (numeral H w) < key (u i) := by
  have mem := pool i
  rw [eq,← inPool_iff] at mem
  have h := s mem ip sub
  exact ⟨h,by rw [eq];exact (cmp _ _ ip mem).mpr h⟩

include m first run src pool s cmp cost

/-- 真实写入值、底名、闭表成员、同一已选项的清根比较及大小。 -/
theorem closed_cell (pick : F.picked (view V g) F.first x) (l : Load R H x z f)
    (a : Frame R z i v) (c : R5WBlocks.Closed R (height R z i) j)
    (out : Store R H x (numeral H (R5WLetterRows.address R (R5WLetterRows.input R z i v e) j)) y) :
    let w := R5WLetterRows.address R (R5WLetterRows.input R z i v e) j
    y = numeral H w ∧ (F.raw F.first).name y = ⊥ ∧ R5WBlocks.member H R d y ∧
      ∃ t p, u t = numeral H p ∧ Below R p w ∧ CleanLT R A (loc R w) (loc R p) ∧
        key y < key (u t) ∧ q.size y < q.size (u t) := by
  intro w
  obtain ⟨rfl,ip,t,p,eq,sub,sz⟩ := R5WCrossSize.closed_cell m first run src pool cost pick l a c out
  obtain ⟨cl,lt⟩ := same_mother pool s cmp ip eq sub
  exact ⟨rfl,closed_tag m src ip,(inPool_iff H R d _).mp ip,t,p,eq,sub,cl,lt,sz⟩
end
end R5WCrossClosed
