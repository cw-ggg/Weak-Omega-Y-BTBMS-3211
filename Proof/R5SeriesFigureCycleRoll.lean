import R5SeriesFigureCycleCopy

/-! 成对搬移末端双零父号位和紧邻单头。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Series.Figure.Gate.Cycle
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open Grid (Trace dbl Stamp)
open OneY.Normalization (push)
variable {K j n a u m : ℕ} {v y : GeneratedExpr} {z x : Cut} {A B : Table}

noncomputable section

theorem roll_last (b : Grid.Roll A B a 2) (l : a ≤ m) (h : A.Peak (m+1) G m) :
    B.Peak (m+2+1) G (m+2) := by
  have w := b.base
  have d := b.carry (l.trans (Nat.le_succ _)) h.bound (by change 1 ≤ a;omega) h.bit
  rw [push_right l] at d
  refine ⟨d,?_⟩
  intro g i r
  obtain ⟨k,c,q,o,f⟩ := b.back (by omega : a < m+1) h.bound r
  have e := (h.high q).1.antisymm (minG q)
  rw [map_left (valid q) (by rw [e];change 1 ≤ a;omega),e] at f
  exact ⟨f,fun _ => Nat.le_of_lt_succ (Table.lt r)⟩

namespace Source
variable (b : Source K v z a u y x)
include b

theorem last (n : ℕ) : (term b.head n).Peak (a+2*n+1) G (a+2*n) := by
  induction n with
  | zero => rw [b.ground,Nat.mul_zero,Nat.add_zero];exact b.block.adj
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact roll_last (b.periodic n) (Nat.le_add_right _ _) ih

theorem down : Stamp b.head.down (board v).n 2 2 :=
  Stamp.pop b.head (b.block.stamp.same (b.over.same b.head.left))

theorem mark (n : ℕ) : Stamp (term b.head n) (a+2*n) 2 2 := by
  induction n with
  | zero => rw [b.ground,Nat.mul_zero,Nat.add_zero];exact b.block.stamp
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      rw [show a+2*(0+1) = (board v).n from b.block.word.symm]
      exact b.down.same (fun {_ _} => by rw [← Move.lower,(take_same _ _ (Nat.lt_succ_self _))])
    have d := (b.periodic n).stamp (by omega : a < a+2*n) ((b.real _).cross (by decide)) ih
    rw [push_left b.block.live] at d
    rw [Nat.mul_succ,← Nat.add_assoc];exact d

theorem copied_block (n : ℕ) : Block (term b.head n) (code (child x n)).columns (a+2*n) (u+2*n) :=
  ⟨b.block.live.trans_le (Nat.le_add_right _ _),b.block.pos.trans_le (Nat.le_add_right _ _),b.word n,
    b.count n,b.mark n,b.last n,(b.col_at n).1,(b.col_at n).2⟩

theorem mark_at (n : ℕ) : Stamp (term b.head (n+1)) (term b.head n).n 2 2 := by
  rw [b.word,show a+2*n+2 = a+2*(n+1) by omega];exact b.mark _

theorem last_at (n : ℕ) : (term b.head (n+1)).Peak ((term b.head n).n+1) G (term b.head n).n := by
  rw [b.word,show a+2*n+2 = a+2*(n+1) by omega];exact b.last _

end Source
end
end R5Series.Figure.Gate.Cycle
