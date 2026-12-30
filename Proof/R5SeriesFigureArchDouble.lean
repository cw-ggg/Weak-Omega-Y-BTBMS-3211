import R5SeriesFigureArchLevel

/-! 双零父号位后若能接上指向它的双头，则可将此前缀本身作为闭段指标。 -/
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
open Fall (Over Double)

theorem doubleBridge (k : Step K v z y x) (o : Over K A (board y))
    (s : Stamp A (board y).n (board v).n 2) : ∃ w C,
    Bridge K (board y).n (board v).n C (board y) (board w) ∧
    (board w).take (board y).n = board y := by
  let h := s.basic
  let p := h.mark
  let e := (board y).n
  let l := p.left
  have g : 2 < (board v).n := by
    have b := congrArg Table.n k.base.front;rw [take_n,begin_n (by omega)] at b;omega
  have i := o.slice.cross (by decide : 0 < 1)
  have b : Linked A 2 (board y).n := fun {_} e a => (o.same a).mp (k.level.linked e a)
  have f := h.next g i b 0
  have c : Cross (term p 0) 2 e := fun ⦃_ _ _⦄ u v q => ⟨(i.next p le_rfl 0 u v q).1,by unfold e;omega⟩
  have d : Cross (term p 1) e 2 := fun ⦃_ _ _⦄ u v q => ⟨(f.limit u v q).1,by decide⟩
  have b0 : term p 0 = board y := by rw [term_zero,o.front]
  have t := Shift.term_slice o.slice o.size p le_rfl 1
  obtain ⟨w,r⟩ := t.real
  refine ⟨w,(term p 1).take (e+1),?_,by rw [r,term_cut _ _ le_rfl,o.front]⟩
  rw [r]
  have a0 : Slice K (term p 0) := by rw [b0];exact k.over.slice
  have z0 : Bridge K e (board v).n ((term p 1).take (e+1)) (term p 0) (term p 1) := by
    refine ⟨a0.real,t.real,by rw [b0];omega,?_,a0.base,fun _ => rfl,a0.attached,t.attached,f,?_,?_⟩
    · rw [term_n,term_n,border,border,Nat.one_mul,Nat.zero_mul];unfold e;omega
    · intro g i k s w u
      rw [mv_shift l.le s,mv_shift l.le (s.trans (Table.lt u).le),mv_slide c u s l.le]
      exact (periodic p 0).carry w u
    intro g i k s w u
    have h0 := s.trans (Table.lt u).le
    apply (periodic p 0).reflect
    · rw [term_n] at w ⊢;unfold border at *;unfold e at *;unfold mv;split <;> omega
    rw [mv_unshift l.le s,mv_unshift l.le h0,mv_slide_rev d u s l.le]
    exact u
  rw [b0] at z0;exact z0

theorem double (k : Step K v z y x) (tr : ∃ P, Trace (board v) (code z).columns P ∧ P 2 0)
    (d : Double K (board y) (code x).columns (board v).n 2 (code z).columns.length 0)
    (b : Short K (four (raw v z))) : Holds K (raw v z) (four (raw v z)) := by
  obtain ⟨A,t,o,s,c⟩ := d
  obtain ⟨w,_,g,e⟩ := doubleBridge k o s
  rw [k.eq] at b ⊢
  exact ⟨_,_,_,_,_,_,_,_,rfl,rfl,k,tr,b,⟨_,g⟩,e,Cycle.once c k.level.fixed.ready⟩

end
end R5Series.Figure.Gate.Arch
