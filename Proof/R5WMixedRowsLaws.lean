import R5WMixedRowsUnbounded
import R5WMixedDecode

/-! From the single bounded audit to all pairs in an old descending input. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5WMixedRows
open R5WInternal R5WCode R5WBlocks R5WBranches R5WPool R5WMixed OneY.PairPTO.ACA Second
open OmegaY.PTO.Gap Thin Reduct HeadClock R5WDescent R5WHistory Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {m : Nat} {D : Decoder m} {Q : Extra m}
  {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {d h : Num V → Num V} {x y i j : Num V}

theorem available (s : Source R D d) (b : Book R H D Q d h) (w : InPool R d x) :
    ∃ a, ∀ u, a ≤ u → x < R.S u ∧ Realized R m u x := by
  obtain ⟨n,e,o⟩ := w
  have p := (s.marked n).2.1
  have t := root R p (s.inspect n) e o
  have small : R.zero < d n := ((zero_le R _).trans_lt t.closed.1).trans_le
    ((p.1 _ t.bound).1.trans t.bound)
  refine ⟨max x (h n),fun u l => ⟨(lt_next R).mpr (max_le_iff.mp l).1,t.closed,
    h n,(lt_next R).mpr (max_le_iff.mp l).2,?_⟩⟩
  have eq : terminal R m (h n) = d n := (b.finish n).2
  rw [eq]; exact ⟨small.ne',t.listed⟩

theorem less_cell (s : Source R D d) (p : InPool R d x) (q : InPool R d y)
    (hi : i < count R x) (hj : j < count R y) :
    Less R D x i y j ↔ lt D R (R.pair (atSite R x i) (atSite R y j)) := by
  rw [less_iff R D hi hj,atSite,atSite,R5WBranches.index,R5WBranches.index,
    ((s.atRoot R p).move _ (direct R hi).2.1).2.1,((s.atRoot R q).move _ (direct R hj).2.1).2.1]
  rfl

theorem laws (names : BareRun.Named H) (s : Source R D d) (b : Book R H D Q d h)
    (ad : Admissible H (OldInduction.old H ∘ d)) (fall : ∀ i j, i < j → Earlier R (d j) (d i))
    (ok : ∀ n, (audit D).check R (d n)) : RowLaws R D d := by
  constructor
  · intro x w i j ij hj
    obtain ⟨a,t⟩ := available R s b w
    obtain ⟨n,r⟩ := unbounded R names ad fall a
    obtain ⟨u,v⟩ := t _ r
    exact mt (less_cell R s w w (ij.trans_lt hj) hj).mpr ((ok n _ u v).1 _ hj _ ((lt_next R).mpr ij))
  intro x y p q l
  obtain ⟨a,t⟩ := available R s b p
  obtain ⟨c,z⟩ := available R s b q
  obtain ⟨n,r⟩ := unbounded R names ad fall (max a c)
  obtain ⟨u,v⟩ := t _ (max_le_iff.mp r).1
  obtain ⟨w,g⟩ := z _ (max_le_iff.mp r).2
  obtain ⟨i,hi,pre,diff⟩ := (ok n _ u v).2 _ w g l
  refine ⟨i,hi,?_,fun ix => (less_cell R s p q ix hi).mp (diff ix)⟩
  intro j hj
  obtain ⟨f,k,o⟩ := pre j hj
  exact ⟨f,mt (less_cell R s p q f (hj.trans hi)).mpr k,mt (less_cell R s q p (hj.trans hi) f).mpr o⟩
end
end R5WMixedRows
