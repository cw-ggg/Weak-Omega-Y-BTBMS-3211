import R5SeriesFigureArchHigh

/-! 末双头同根展开时，两侧的每个相邻孩子均携带相同闭段。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Series.Figure.Gate.Arch
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global.Level (Slice)
open Grid (Trace Roll Stamp dbl)
open Layer (Points After)
open Nest (Level Bridge Matched)
open Fall (Step Mark four)
open OneY.Normalization (push)
variable {K j r i n a d e h : ℕ} {v y u w : GeneratedExpr} {z x t b : Cut}
  {A B C D : Table} {p q s : Data}
noncomputable section
open R5Global.Exponents (Shift)
namespace Peak
variable (f : Peak K v z y x w t)
include f

theorem fixed (n : ℕ) : EqualFixed (term f.mark.peak n) (child t n) := by
  obtain ⟨P,g,h⟩ := f.trace
  have q : Trace ((board w).take (board y).n) (code x).columns P := by rw [f.over.front];exact g
  have w0 := f.wide
  induction n using Nat.strong_induction_on with
  | h n ih => exact Grid.solve _ (Grid.ending f.mark.basic (by omega) (f.over.slice.cross (by decide)) q h f.col n ih) rfl

theorem bridge (n : ℕ) : Bridge K (board y).n (board v).n f.mark.peak.down
    (term f.mark.peak n) (term f.mark.peak (n+1)) := by
  let p := f.mark.peak
  let e := (board y).n
  have l := p.left
  have g := f.wide
  have i := f.over.slice.cross (by decide : 0 < 1)
  have b0 : Linked (board w) 2 (board y).n := fun {_} e a => (f.over.same a).mp (f.step.level.linked e a)
  have h := f.mark.basic.next (by omega) i b0 n
  have c : Cross (term p n) 2 e := fun ⦃_ _ _⦄ u v q => ⟨(i.next p le_rfl n u v q).1,by unfold e;omega⟩
  have d : Cross (term p (n+1)) e 2 := fun ⦃_ _ _⦄ u v q => ⟨(h.limit u v q).1,by decide⟩
  have a0 := Shift.term_slice f.over.slice f.over.size p le_rfl n
  have t0 := Shift.term_slice f.over.slice f.over.size p le_rfl (n+1)
  refine ⟨a0.real,t0.real,by rw [term_n];exact l.le.trans (border_ge _ _ _),?_,a0.base,?_,a0.attached,t0.attached,h,?_,?_⟩
  · rw [term_n,term_n,border,border,Nat.succ_mul];omega
  · intro _
    have w0 : e+1 ≤ border e 2 (n+1) := by rw [border,Nat.succ_mul];unfold e;omega
    exact take_eq (((take_same _ _).restrict w0).trans (tiles p _).start)
      (by rw [term_n];exact w0) p.down_n
  · intro g i k s w u
    rw [mv_shift l.le s,mv_shift l.le (s.trans (Table.lt u).le),mv_slide c u s l.le]
    exact (periodic p n).carry w u
  intro g i k s w u
  have h0 := s.trans (Table.lt u).le
  apply (periodic p n).reflect
  · rw [term_n] at w ⊢;unfold border at *;rw [Nat.succ_mul] at w;unfold mv;split <;> omega
  rw [mv_unshift l.le s,mv_unshift l.le h0,mv_slide_rev d u s l.le]
  exact u

theorem step_code (n : ℕ) : code (child t (n+1)) =
    Socket.out (code x).columns (code z).columns.length (code (child t n)) := by
  have m : code t = (code x).snoc ((R5PointAnchor.bare ((code z).columns.length+1)).snoc 1 .nil) :=
    TBMSY.BTBMS.NER.Raw.Scope.cols_inj f.col
  obtain ⟨zs,h,_⟩ := f.step.level.fixed.ready.2
  let d := R5PointAnchor.bare ((code z).columns.length+1)
  have kids (i : ℕ) : (code (child t i)).columns = (code x).columns ++
      R5PointAnchor.blocks zs d (code x).columns.length 0 i := by
    have f0 := R5PointAnchor.cut_root h d i
    rw [← m] at f0
    rw [R5PointAnchor.next_code f0,TBMSY.Band.list_columns]
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [kids,R5PointAnchor.recursion h,← kids,Socket.out_cols,Socket.run,Socket.full (f.fixed n).ready]

theorem active : R5PointAnchor.Live (code t) := by
  refine ⟨code x,R5PointAnchor.bare ((code z).columns.length+1),1,.nil,?_⟩
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj;rw [f.col,TBMS.Native.Expr.columns];rfl

end Peak
end
end R5Series.Figure.Gate.Arch
