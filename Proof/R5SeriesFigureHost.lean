import R5SeriesFigureLevel

/-! 末双头归零的母项同时给出一列弱侧平移和一列普通侧挂接。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Series.Figure.Nest
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child bare)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Grid (Stamp dbl Trace)
open Layer (Points)
open TBMS.Native (Column)
open OneY.Normalization (push)
noncomputable section
variable {K j n : ℕ} {y u v : GeneratedExpr} {x z : Cut} {p : Data}

structure Host (K j : ℕ) (y : GeneratedExpr) (x : Cut) : Prop where
  wide : 3 ≤ j
  len : (code x).columns.length = j+1
  shape : Shape K (board y) (code x).columns
  mark : Stamp (board y) (j+2) (j+1) 2
  col : (code x).columns = (code x).columns.take j ++ [dbl (j-1) 0]

theorem host (h : Last j p) (r : tierY p.1 = K) : ∃ y x, p = raw y x ∧ Host K j y x := by
  obtain ⟨k,a⟩ := h.path
  have t := a.good
  obtain rfl : k = K := t.tier.1.symm.trans r
  obtain ⟨y,x,rfl,s⟩ := t
  have l := h.wide
  have w : (code x).columns.length = j+1 := h.len
  have e : (code x).columns[j]? = some (dbl (j-1) 0) := h.mark
  obtain ⟨f,m,q,_,_,b⟩ := s.atCol (j:=j) (by omega) (by omega)
  rw [e] at b;cases b
  rw [show j-1+2=j+1 by omega] at q
  refine ⟨y,x,rfl,l,w,s,q,?_⟩
  have a := List.take_succ_eq_append_getElem (l:=(code x).columns) (i:=j) (by omega)
  rw [List.getElem?_eq_getElem (by omega)] at e
  rw [← w,List.take_length,Option.some.inj e] at a;exact a

namespace Host

theorem size (b : Host K j y x) : (board y).n = j+2+1 := by rw [b.shape.len,b.len]

theorem count (b : Host K j y x) : ((code x).columns.take j).length = j := by
  rw [List.length_take,b.len,min_eq_left (by omega)]

theorem site (b : Host K j y x) : ∃ P, Trace ((board y).take (j+2)) ((code x).columns.take j) P ∧
    P (j+1) (j-1) := by
  have l := b.wide
  obtain ⟨P,z,s⟩ := (b.shape.take l).trace
  have t := s (i:=j-1) (.inr (by omega)) (by rw [b.count];omega)
  rw [show j-1+2=j+1 by omega] at t;exact ⟨_,z,t⟩

theorem fixed (b : Host K j y x) (n : ℕ) : EqualFixed (term b.mark.peak n) (child x n) := by
  obtain ⟨P,t,s⟩ := b.site
  have l := b.wide
  induction n using Nat.strong_induction_on with
  | h n ih => exact Grid.solve _ (Grid.ending b.mark.basic (by omega) b.shape.cross t s b.col n ih) rfl

theorem level (b : Host K j y x) (n : ℕ) : Level K (board (OmegaY.PTO.child y n)) (child x n) := by
  obtain ⟨P,t,s⟩ := b.site
  have l := b.wide
  rw [native y b.size b.mark.peak]
  exact ⟨by rw [term_cut _ _ (by omega),b.shape.beginY],
    (Grid.ending b.mark.basic (by omega) b.shape.cross t s b.col n (fun i _ => b.fixed i)).chain,
    b.shape.attached.next _ le_rfl n,b.fixed n⟩

theorem bridge (b : Host K j y x) (n : ℕ) : Bridge K (j+2) (j+1) b.mark.peak.down
    (term b.mark.peak n) (term b.mark.peak (n+1)) := by
  have l := b.wide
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
    rw [mv_shift a.le s,mv_shift a.le (s.trans (lt u).le),mv_slide c u s a.le]
    exact (periodic q n).carry w u
  intro g i k s w u
  have h := s.trans (lt u).le
  apply (periodic q n).reflect
  · rw [term_n] at w ⊢;unfold border at *;rw [Nat.succ_mul] at w;unfold mv;split <;> omega
  rw [mv_unshift a.le s,mv_unshift a.le h,mv_slide_rev d u s a.le]
  exact u

end Host
end
end R5Series.Figure.Nest
