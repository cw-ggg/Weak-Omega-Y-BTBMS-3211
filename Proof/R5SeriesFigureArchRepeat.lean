import R5SeriesFigureArchEntry

/-! 一个双零父号和任意长度的闭段组成重复块。用实际末单头作母项。 -/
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

def iterate (s q : Data) : ℕ → Data := Nat.rec (motive:=fun _ => Data) s (fun _ t => roof t q)

theorem iterate_succ (s q : Data) (n : ℕ) : iterate s q (n+1) = roof (iterate s q n) q := rfl

noncomputable section
open Fall (Over)

structure Source (K : ℕ) (u : GeneratedExpr) (b : Cut) (a i : ℕ) (v : GeneratedExpr) (z : Cut)
    (y : GeneratedExpr) (x : Cut) : Prop where
  cap : Short K (raw u b)
  live : 2 < a
  pos : 0 < i
  wide : i < (code z).columns.length
  stamp : Stamp (board v) a 2 2
  inside : ∃ C, Bridge K (a+1) a C (board u) (board v)
  out : (code z).columns = Socket.run ((code z).columns.take i ++ [dbl 0 0]) i (code b)
  level : Level K (board v) z
  trace : ∃ P, Trace (board v) (code z).columns P
  over : Over K (board y) (board v)
  head : (board y).Peak (board v).n G a
  last : (code x).columns = (code z).columns ++ [R5PointAnchor.bare (i+1)]

def Loop (K : ℕ) (s q t : Data) := ∃ u b a i v z y x,
  q = raw u b ∧ s = raw v z ∧ t = raw y x ∧ Source K u b a i v z y x

namespace Source
variable (f : Source K u b a i v z y x)
include f

theorem col : (code z).columns[i]? = some (dbl 0 0) := by
  have l : ((code z).columns.take i).length = i := by rw [List.length_take,min_eq_left f.wide.le]
  conv => lhs;rw [f.out,Socket.run,List.append_assoc]
  rw [List.getElem?_append_right l.le,l,Nat.sub_self];rfl

theorem rep : Grid.repeatable (code z).columns i (dbl 0 0) x :=
  Grid.bare_repetition f.last f.col f.pos f.pos

theorem real (n : ℕ) : Slice K (term f.head n) :=
  R5Global.Exponents.Shift.term_slice f.over.slice f.over.size f.head f.live.le _

theorem ground : term f.head 0 = board v := by rw [term_zero,f.over.front]

theorem more (n : ℕ) : (term f.head (n+1)).n = (term f.head n).n + ((board v).n-a) :=
  (Grid.roll f.head f.live n).length

theorem long (n : ℕ) : a < (term f.head n).n := by
  rw [term_n];exact f.head.left.trans_le (border_ge _ _ _)

theorem mark (n : ℕ) : Stamp (term f.head (n+1)) (term f.head n).n 2 2 := by
  induction n with
  | zero =>
    rw [f.ground]
    have k := Stamp.pop f.head (f.stamp.same (f.over.same f.head.left))
    exact k.same (fun {_ _} => by rw [← Move.lower,(take_same _ _ (Nat.lt_succ_self _))])
  | succ n ih =>
    have g := (Grid.roll f.head f.live (n+1)).stamp (f.long n) ((f.real _).cross (by decide)) ih
    rw [push_left f.live,← f.more] at g;exact g

theorem moved (n : ℕ) : ∃ C, Bridge K ((term f.head n).n+1) (term f.head n).n C
    (board u) (term f.head (n+1)) := by
  induction n with
  | zero =>
    obtain ⟨_,q⟩ := f.inside
    have e := Grid.roll f.head f.live 0;rw [f.ground] at e
    have g := shifted q e (Nat.lt_succ_self _) (f.real _)
    have h := f.head.left
    rw [f.ground]
    rw [push_at,show a+((board v).n-a)=(board v).n by omega,
      show a+1+((board v).n-a)=(board v).n+1 by omega] at g
    exact ⟨_,g⟩
  | succ n ih =>
    obtain ⟨_,q⟩ := ih
    have g := shifted q (Grid.roll f.head f.live (n+1)) (Nat.lt_succ_of_lt (f.long n)) (f.real _)
    rw [push_right (f.long n).le,← f.more,show (term f.head n).n+1+((board v).n-a) =
      (term f.head (n+1)).n+1 by rw [f.more];omega] at g
    exact ⟨_,g⟩

end Source
end
end R5Series.Figure.Gate.Arch
