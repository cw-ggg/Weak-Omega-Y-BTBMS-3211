import R5SeriesFigureGateNew

/-! 末双头归零的母项同时给出一列弱侧平移和一列普通侧挂接。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Series.Figure.Gate
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child bare)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Grid (Stamp dbl Trace)
open Layer (Points)
open TBMS.Native (Column)
open OneY.Normalization (push)
open Nest (Bridge Level Real)
noncomputable section
variable {K j r n : ℕ} {y u v : GeneratedExpr} {x z : Cut} {p : Data}

structure Anchor (K j r : ℕ) (y : GeneratedExpr) (x : Cut) : Prop where
  live : 2 ≤ r
  earlier : r < j
  wide : 3 ≤ j
  len : (code x).columns.length = j+1
  shape : Shape K (board y) (code x).columns
  mark : Stamp (board y) (j+2) (r+2) 2
  col : (code x).columns = (code x).columns.take j ++ [dbl r 0]

theorem anchor (a : Roof K j r p) (t : 0 < r) : ∃ y x, p = raw y x ∧ Anchor K j r y x := by
  obtain ⟨_,o,w⟩ := a.public
  obtain ⟨y,x,rfl,s⟩ := a.good
  have h := a.wide
  have n : (code x).columns.length = j+1 := a.len
  have d : (code x).columns[j]? = some (dbl r 0) := a.mark
  obtain ⟨u,m,q,_,_,b⟩ := s.atCol (j:=j) (by omega) (by omega)
  rw [d] at b;cases b
  have v := List.take_add_one (l:=(code x).columns) (i:=j)
  rw [List.take_of_length_le n.le,d] at v
  exact ⟨_,_,rfl,o.resolve_left t.ne',w,h,n,s,q,v⟩

namespace Anchor

theorem size (b : Anchor K j r y x) : (board y).n = j+2+1 := by rw [b.shape.len,b.len]

theorem count (b : Anchor K j r y x) : ((code x).columns.take j).length = j := by
  rw [List.length_take,b.len,min_eq_left (by omega)]

theorem site (b : Anchor K j r y x) : ∃ P, Trace ((board y).take (j+2)) ((code x).columns.take j) P ∧
    P (r+2) r := by
  have l := b.wide
  obtain ⟨P,z,s⟩ := (b.shape.take l).trace
  exact ⟨_,z,s (.inr b.live) (by rw [b.count];exact b.earlier)⟩

theorem fixed (b : Anchor K j r y x) (n : ℕ) : EqualFixed (term b.mark.peak n) (child x n) := by
  obtain ⟨P,t,s⟩ := b.site
  have life := b.live
  induction n using Nat.strong_induction_on with
  | h n ih => exact Grid.solve _ (Grid.ending b.mark.basic (by omega) b.shape.cross t s b.col n ih) rfl

theorem level (b : Anchor K j r y x) (n : ℕ) : Level K (board (OmegaY.PTO.child y n)) (child x n) := by
  obtain ⟨P,t,s⟩ := b.site
  have l := b.wide
  have life := b.live
  rw [native y b.size b.mark.peak]
  exact ⟨by rw [term_cut _ _ (by omega),b.shape.beginY],
    (Grid.ending b.mark.basic (by omega) b.shape.cross t s b.col n (fun i _ => b.fixed i)).chain,
    b.shape.attached.next _ le_rfl n,b.fixed n⟩

theorem bridge (b : Anchor K j r y x) (n : ℕ) : Bridge K (j+2) (r+2) b.mark.peak.down
    (term b.mark.peak n) (term b.mark.peak (n+1)) := by
  have l := b.wide
  have life := b.live
  let q := b.mark.peak
  have a := q.left
  obtain ⟨_,t,_⟩ := b.shape.trace
  have f := b.mark.basic.next (by omega) b.shape.cross (fun {_} s w => t.chain s (w.trans q.bound)) n
  have c : Cross (term q n) 2 (j+2) := fun ⦃_ _ _⦄ u v e =>
    ⟨(b.shape.cross.next q le_rfl n u v e).1,by omega⟩
  have d : Cross (term q (n+1)) (j+2) 2 := fun ⦃_ _ _⦄ u v e => ⟨(f.limit u v e).1,by decide⟩
  have r : Real (board y) := ⟨y,rfl⟩
  refine ⟨r.copy b.size _ _,r.copy b.size _ _,
    by rw [term_n];exact a.le.trans (border_ge _ _ _),
    by rw [term_n,term_n,border,border,Nat.succ_mul];omega,
    by rw [term_cut _ _ a.le,← take_take _ (by decide : 2 ≤ 5),b.shape.beginY,begin2 (by omega : 1 ≤ K+2)],
    ?_,b.shape.attached.next _ le_rfl _,b.shape.attached.next _ le_rfl _,f,?_,?_⟩
  · intro _
    have w : j+2+1 ≤ border (j+2) 2 (n+1) := by rw [border,Nat.succ_mul];omega
    exact take_eq (((take_same _ _).restrict w).trans (tiles q _).start)
      (by rw [term_n];exact w) q.down_n
  · intro g i k s w u
    rw [mv_shift a.le s,mv_shift a.le (s.trans (Table.lt u).le),mv_slide c u s a.le]
    exact (periodic q n).carry w u
  intro g i k s w u
  have h := s.trans (Table.lt u).le
  apply (periodic q n).reflect
  · rw [term_n] at w ⊢;unfold border at *;rw [Nat.succ_mul] at w;unfold mv;split <;> omega
  rw [mv_unshift a.le s,mv_unshift a.le h,mv_slide_rev d u s a.le]
  exact u

open TBMSY.BTBMS.NER.Raw in
theorem next_code (b : Anchor K j r y x) (n : ℕ) :
    code (child x (n+1)) = Socket.out ((code x).columns.take j) r (code (child x n)) := by
  obtain ⟨_,t,_⟩ := b.site
  obtain ⟨_,zs,yc,_⟩ := t.safe
  let cs := (code x).columns.take j
  let X := TBMS.Native.Expr.ofColumns cs
  have xf : X.columns = cs := TBMSY.Band.list_columns _
  have xh : X.columns = .nil :: zs := xf.trans yc
  let d := R5PointAnchor.bare (r+1)
  have kids (i : ℕ) : (code (child x i)).columns = X.columns ++
      R5PointAnchor.blocks zs d X.columns.length 0 i := by
    have f := R5PointAnchor.cut_root xh d i
    have y0 : code x = X.snoc (d.snoc 1 .nil) := by
      apply Scope.cols_inj;rw [b.col,TBMS.Native.Expr.columns,xf];rfl
    rw [← y0] at f
    rw [R5PointAnchor.next_code f,TBMSY.Band.list_columns]
  apply Scope.cols_inj
  rw [kids,R5PointAnchor.recursion xh,← kids,xf,Socket.out_cols,Socket.run,Socket.full (b.fixed n).ready]

end Anchor
end
end R5Series.Figure.Gate
