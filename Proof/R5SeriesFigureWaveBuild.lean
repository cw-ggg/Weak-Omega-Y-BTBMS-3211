import R5SeriesFigureWaveRoot

/-! 复制公开位后截取两个新位置。末位沿底行降为紧邻单头。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Series.Figure.Gate.Wave
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (child code)
open R5WReselectReview (Cut)
open R5Global.Level (Slice)
open R5Global.Exponents (Shift)
open Grid (Trace Stamp dbl)
open Layer (Points)
open Nest (Level)
open Fall (Single Double Mark Over Step)
noncomputable section
variable {K j r a i u : ℕ} {y v : GeneratedExpr} {x z t : Cut} {p q s : Data}
  {A B : Table} {P : Points} {cs : List TBMS.Native.Column}

theorem drop_last (w : Over K A B) (g : A G a B.n) (h : B.n = a+1) (u : 2 ≤ B.n) :
    ∃ C, Over K C B ∧ C.Peak B.n G a := by
  induction A using Table.wellFounded.transGen.induction with
  | h A ih =>
    obtain ⟨d,k,p⟩ := (split_last A B.n).resolve_left (fun b => b g)
    rcases (minG p.bit).eq_or_lt with rfl|l
    · exact ⟨A,w,g,fun {_ _} b => ⟨(p.high b).1,fun _ => by have := Table.lt b;omega⟩⟩
    have m : 2 ≤ k := by
      by_contra! d
      exact l.ne ((w.slice.cross (by decide : 0 < 1) d u p.bit).1).symm
    exact ih _ (p.desc w.size) (w.lower p m) ((p.lower_iff l).mpr g)

theorem carry_double (s : Stamp A a 2 2) (t : Stamp B a 2 2)
    (v : Attached A 0 2) (u : Attached B 0 2) {h i} (b : A h i a) : B h i a := by
  rcases lt_or_ge i 2 with l|l
  · exact (u (Nat.zero_le _) l (Table.lt t.low).le (bound t.low)).mpr
      ((v (Nat.zero_le _) l (Table.lt s.low).le (bound s.low)).mp b)
  rcases s.limit b with ⟨rfl,m⟩|⟨rfl,m⟩ <;> rw [m.antisymm l]
  · exact t.low
  exact t.high

theorem next_weak (b : Root K (board v) cs a u) (f : Step K v z y x) :
    ∃ C, Over K C (board y) ∧ C.Peak (board y).n G (board v).n := by
  obtain ⟨A,t,c,g,_⟩ := b.above
  have d := b.wide
  have w := b.long
  have l : (board y).n < (term g 1).n := by rw [f.over.size,term_n,border,one_mul];omega
  have root : Stamp g.down (board v).n 2 2 := Stamp.pop g (b.stamp.same (c.same g.left))
  have old := (Grid.roll g d 0).carry (by omega : a ≤ a+1)
    (by rw [term_zero,c.front];exact w) (by change 1 ≤ a;omega : G.size ≤ a)
    (by rw [term_zero,c.front];exact b.edge : term g 0 G a (a+1))
  rw [push_at,Nat.add_sub_of_le g.left.le,
    show a+1+((board v).n-a) = (board y).n by rw [f.over.size];omega] at old
  have e : (term g 1).take (board y).n = board y := by
    rw [f.over.size,Move.lower]
    apply Table.ext (g.down_n.trans f.over.size.symm)
    intro h i j u0
    rw [g.down_n] at u0
    rcases (Nat.le_of_lt_succ u0).eq_or_lt with rfl|u0
    · have q := (c.lower g d.le).slice.attached
      exact ⟨carry_double root f.mark q f.level.attached,carry_double f.mark root f.level.attached q⟩
    rw [g.down_same u0,← c.same u0,f.over.same u0]
  apply drop_last (A:=(term g 1).take ((board y).n+1)) _ (take_bit.mpr ⟨Nat.lt_succ_self _,old⟩)
    f.over.size (by rw [f.over.size];omega)
  exact ⟨Shift.cut (Shift.term_slice c.slice c.size g d.le _) (by have := f.over.size;omega),
    by rw [take_n,min_eq_left l],by rw [take_take _ (Nat.le_succ _),e]⟩

end
end R5Series.Figure.Gate.Wave
