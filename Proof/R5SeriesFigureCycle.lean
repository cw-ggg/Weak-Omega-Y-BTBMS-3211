import R5SeriesFigureWaveDirect

/-! 当一个双零父号位后有指向它的两个单头时，第二个单头的展开逐块复制前两列。 -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace R5Series.Figure.Gate.Cycle
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open Grid (Stamp Trace dbl)
open Layer (Points)
open Fall (Over Single four)
open Wave (peak)
open Nest (Level Matched)
open R5Global.Exponents (Shift)
variable {K j r i n a u : ℕ} {v y w : GeneratedExpr} {z x t : Cut} {s p : Data}
  {A B : Table} {cs : List TBMS.Native.Column} {P : Points}

def iterate (s : Data) : ℕ → Data := Nat.rec (motive:=fun _ => Data) s (fun _ => peak)

theorem iterate_succ (s : Data) (n : ℕ) : iterate s (n+1) = peak (iterate s n) := rfl

noncomputable section

structure Block (A : Table) (cs : List TBMS.Native.Column) (a u : ℕ) : Prop where
  live : 2 < a
  pos : 0 < u
  word : A.n = a+2
  count : cs.length = u+2
  stamp : Stamp A a 2 2
  adj : A.Peak (a+1) G a
  col : cs[u]? = some (dbl 0 0)
  last : cs[u+1]? = some (R5PointAnchor.bare (u+1))

structure Source (K : ℕ) (v : GeneratedExpr) (z : Cut) (a u : ℕ) (y : GeneratedExpr) (x : Cut) : Prop where
  level : Level K (board v) z
  trace : ∃ P, Trace (board v) (code z).columns P ∧ P a u
  block : Block (board v) (code z).columns a u
  over : Over K (board y) (board v)
  head : (board y).Peak (board v).n G a
  col : (code x).columns = (code z).columns ++ [R5PointAnchor.bare (u+1)]

def Loop (K : ℕ) (s : Data) := ∃ v z a u y x, s = raw v z ∧ Source K v z a u y x

namespace Source
variable (b : Source K v z a u y x)
include b

theorem width : (board v).n-a = 2 := by have := b.block.word;omega

theorem length : (code z).columns.length-u = 2 := by have := b.block.count;omega

theorem periodic (n : ℕ) : Grid.Roll (term b.head n) (term b.head (n+1)) a 2 := by
  have g := Grid.roll b.head b.block.live n
  rw [b.width] at g;exact g

theorem word (n : ℕ) : (term b.head n).n = a+2*n+2 := by
  rw [term_n,border,b.width,b.block.word,mul_comm n];omega

theorem real (n : ℕ) : R5Global.Level.Slice K (term b.head n) :=
  Shift.term_slice b.over.slice b.over.size b.head b.block.live.le _

theorem path (n : ℕ) : ∃ P, Trace (term b.head n) (code (child x n)).columns P := by
  obtain ⟨P,e,k⟩ := b.trace
  have o : Trace ((board y).take (board v).n) (code z).columns P := by rw [b.over.front];exact e
  exact o.expose k b.block.live (b.over.slice.cross (by decide)) b.head b.col n

theorem ground : term b.head 0 = board v := by rw [term_zero,b.over.front]

theorem copied (n : ℕ) : (term b.head (n+1)).take (term b.head n).n = term b.head n := by
  rw [term_n,term_head]

theorem fixed (n : ℕ) : Level K (term b.head n) (child x n) := by
  obtain ⟨_,c⟩ := b.path n
  have m : 5 ≤ (board v).n := by have := b.block.live;rw [b.block.word];omega
  exact ⟨by rw [term_cut _ _ m,← take_take _ m,b.over.front,b.level.front],c.chain,(b.real n).attached,
    Grid.solve _ c rfl⟩

theorem repetition : Grid.repeatable (code z).columns u (dbl 0 0) x :=
  Grid.bare_repetition b.col b.block.col b.block.pos b.block.pos

end Source
end
end R5Series.Figure.Gate.Cycle
