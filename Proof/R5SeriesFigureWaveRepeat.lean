import R5SeriesFigureWavePeak

/-! 紧邻单头的全部孩子依次为同根 ε 后继。 -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace R5Series.Figure.Gate.Wave
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (child code)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Grid (Trace Stamp dbl)
open Layer (Points)
open Nest (Level Matched)
open Fall (Single Mark Over Step four Base Floor)
open Affine (num)
open R5Global.Exponents (Shift)
noncomputable section
variable {K j r a i u n : ℕ} {y v w : GeneratedExpr} {x z t : Cut} {p q s : Data}
  {A B : Table} {P : Points} {cs : List TBMS.Native.Column}

theorem root_zero (b : Trace A cs P) : P 2 0 := by
  induction b with
  | base => exact ⟨rfl,rfl⟩
  | mark _ _ _ _ _ _ ih => exact .inl ih
  | part _ _ _ _ _ ih => exact ih

namespace End

variable (b : End K v z y x w t)

theorem peak' (b : End K v z y x w t) : (board w).Peak ((board v).n+1) G (board v).n := by
  rw [← b.length];exact b.lastPeak

theorem size (b : End K v z y x w t) : (board w).n = (board v).n+1+1 := by
  rw [b.overLast.size,b.length]

theorem front (b : End K v z y x w t) : (board w).take ((board v).n+1) = board y := by
  rw [← b.length];exact b.overLast.front

theorem column (b : End K v z y x w t) : (code t) = (code x).snoc (R5PointAnchor.bare ((code z).columns.length+1)) :=
  TBMSY.BTBMS.NER.Raw.Scope.cols_inj b.lastCol

include b in
theorem cols_child (n : ℕ) : (code (child t n)).columns = (code x).columns ++ List.replicate n (dbl 0 0) := by
  apply Nest.Floor.ordinary_copy b.column
  · rw [b.col,TBMS.Native.Expr.columns,List.length_append];rfl
  rw [b.col,TBMS.Native.Expr.columns,List.getElem?_concat_length];rfl

include b in
theorem child_eq (n : ℕ) : row (raw v z) (n+1) = raw (OmegaY.PTO.child w n) (child t n) := by
  have o := b.long
  have h := Nest.Floor.echo b.peak' (by omega) (s:=y.val) b.front.symm
    (fun n => (OmegaY.PTO.child w n).val) (native w b.size b.peak') n
  rw [b.left,List.getLast?_concat,Option.getD_some,List.append_assoc,List.cons_append,List.nil_append,← List.replicate_succ] at h
  refine Prod.ext h.symm (All.cols_inj (p:=row (raw v z) (n+1)) (q:=raw (OmegaY.PTO.child w n) (child t n)) ?_)
  rw [row_cols,List.replicate_succ]
  change (code z).columns ++ _ = (code (child t n)).columns
  rw [b.cols_child,b.col,TBMS.Native.Expr.columns,List.append_assoc];rfl

theorem copies (n : ℕ) : ∃ P, Trace (term b.peak' n) (code (child t n)).columns P := by
  obtain ⟨P,g,c⟩ := b.trace_x
  have e : Trace ((board w).take ((board v).n+1)) (code x).columns P := by rw [b.front];exact g
  exact e.expose c (by have := b.long;omega) (b.overLast.slice.cross (by decide)) b.peak' b.lastCol n

theorem length_child (n : ℕ) : (term b.peak' n).n = (board v).n+1+n := by
  rw [term_n,border,Nat.add_sub_cancel_left,Nat.mul_one]

theorem next_mark (n : ℕ) : Stamp (term b.peak' (n+1)) ((board v).n+1+n) 2 2 := by
  have f := Nest.Floor.copies (n:=n+1) (i:=(board v).n+1+n) b.peak' (by omega) (by omega)
  have k : Stamp (board w) (board v).n 2 2 := b.mark.same (b.overLast.same b.lastPeak.left)
  exact ⟨k.root,k.order,f.last.mp k.low,f.last.mp k.high,fun h => k.limit (f.last.mpr h)⟩

include b in
theorem proven (n : ℕ) : Base K (OmegaY.PTO.child w n) (child t n) := by
  have d := b.long
  have k : 2 ≤ (board v).n := by omega
  have u := Shift.term_slice b.overLast.slice b.size b.peak' k
  obtain ⟨P,c⟩ := b.copies n
  constructor
  · rw [native w b.size b.peak']
    exact ⟨by rw [term_cut _ _ (by omega),b.level_last.front],c.chain,(u n).attached,Grid.solve _ c rfl⟩
  · rw [native w b.size b.peak'];exact ⟨_,c,root_zero c⟩
  rw [native w b.size b.peak']
  refine ⟨_,child t (n+1),⟨u (n+1),?_,?_⟩,?_,?_⟩
  · rw [b.length_child,b.length_child];omega
  · rw [term_n,term_head]
  · rw [b.length_child];exact b.next_mark n
  rw [b.cols_child,b.cols_child,List.replicate_succ',List.append_assoc]

end End

theorem children (b : Mark K j r p s) (n : ℕ) : next (peak s) n = row s (n+1) := by
  obtain ⟨_,_,_,_,_,_,rfl,h⟩ := bound_pair b
  rw [h.value,raw_next,h.child_eq]

theorem floor (b : Mark K j r p s) (n : ℕ) : Floor K (row s n) := by
  cases n with
  | zero => rw [row_zero];exact b.limit
  | succ n =>
    obtain ⟨_,_,_,_,_,_,rfl,h⟩ := bound_pair b
    exact ⟨_,_,h.child_eq n,h.proven n⟩

end
end R5Series.Figure.Gate.Wave
