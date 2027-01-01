import R5ZHZYRoutePay
/-! 以共尾性提取成对解码、染色和附加行运算。 -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace R5ZHZYScan
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WFreeze R5WBranches R5ZHZYCover R5ZHZYScan.Times
noncomputable section
variable {U I : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {m b : ℕ} {d : Num V → Num V} {u : Num V → Old V}
  [LinearOrder I] {key : Old V → I} {r : Ranking H}
namespace Input
open R5WHistory (Answer Parent Listed reply Attached Reaches)
open R5WChanges (Copy used query OnRoute)
open R5WCrossStep (Below depth)
open R5WReselectSend (Record Bill)
open R5WRender (entire originAt)
variable (X : Input H R d u m b) {W : X.E → Row H} (run : X.Done W)
  {x y f h : Old V} {z w s t v i j k r₀ : Num V}
open R5WCrossStep (Child Step Valid below_pr zero_load push_load inherit_slots)
open R5WTerminal (Has Chain Inherit lenAt kid Output markHigh)
variable {a a₀ : O H} {q t₀ : Old V}
variable (ev : Evidence R H d) (cmp : Compares H R decoder d key) (price : R5WCrossSize.Priced R H r)
  (keep : (W X.terminal).keep a) (issue : Issued H a q)
open R5WBlocks (EarlierCol)
open R5WRebase (available Colours Decodes less_iff Append)
include ev

include X in
theorem append : Append R := by
  constructor
  · exact le_antisymm ((X.src.marked R.zero).2.1.1 _ (R5WBlocks.zero_le R _)).1 (R5WBlocks.zero_le R _)
  intro x y z
  obtain ⟨j,l⟩ := ev.large z
  exact (R5WBlocks.snoc R (cert R _ (X.src.marked j).1).1 l rfl).2

theorem Evidence.decode : Decodes R decoder d := by
  have ok (i) : (R5WRebase.decodeAudit decoder).check R (d i) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,g,_⟩ := ev.book.finalCheck i
    exact g.2.1
  intro x f y g B p q a c i j hi hj
  obtain ⟨l,t⟩ := available R ev.book p a
  obtain ⟨k,s⟩ := available R ev.book q c
  obtain ⟨n,r⟩ := ev.large (max l k)
  obtain ⟨u,v,w⟩ := t _ (max_le_iff.mp r).1
  obtain ⟨_,l',e⟩ := s _ (max_le_iff.mp r).2
  have test := ok n _ u _ v w _ l' e
  simp only [R.left_pair,R.right_pair] at test
  obtain ⟨i',m,_⟩ := scan.pos_spec R width hi
  obtain ⟨j',l,_⟩ := scan.pos_spec R width hj
  exact (less_iff R decoder f g B hi hj).trans (test _ i' m _ j' l)

theorem Evidence.colors : Colours R decoder d := by
  have ok (i) : (R5WRebase.colGuard decoder).check R (d i) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,g,_⟩ := ev.book.finalCheck i
    exact g.2.2
  have t (x y) : (EarlierCol R decoder x y ∨ x = y ∨ EarlierCol R decoder y x) ∧ R5WKeys.Flat R decoder x y := by
    obtain ⟨n,l⟩ := ev.large (R.pair x y)
    have w := ok n _ ((R5WBlocks.lt_next R).mpr l)
    rw [R.left_pair,R.right_pair] at w
    exact And.intro w.1 w.2.1
  refine ⟨fun x y => (t x y).1,fun x y => (t x y).2,?_⟩
  intro x f B p a
  obtain ⟨l,t⟩ := available R ev.book p a
  obtain ⟨n,r⟩ := ev.large l
  obtain ⟨u,v,w⟩ := t _ r
  simpa only [R.left_pair,R.right_pair] using (ok n _ v).2.2 _ u w
end Input
end
end R5ZHZYScan
