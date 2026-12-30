import R5SeriesFigureCycle

/-! 两列一组的普通展开。新双头仍指向 0，紧随的单头始终指向新双头。 -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace R5Series.Figure.Gate.Cycle
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open Grid (Trace dbl)
open Layer (Points)
open TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
variable {K j n a u m : ℕ} {v y : GeneratedExpr} {z x : Cut}
  {A : Table} {cs ds : List TBMS.Native.Column}

noncomputable section

theorem tail (b : Block A cs a u) : cs.drop (u+1) = [R5PointAnchor.bare (u+1)] := by
  have l := (List.getElem?_eq_some_iff.mp b.last).1
  rw [List.drop_eq_getElem_cons l,(List.getElem?_eq_some_iff.mp b.last).2,List.drop_eq_nil_of_le b.count.le]

theorem bare (h : u ≤ m) : raiseColumn (u+1) 2 (R5PointAnchor.bare (m+1)) = R5PointAnchor.bare (m+2+1) := by
  unfold R5PointAnchor.bare
  rw [raiseColumn,Socket.bump_succ,TBMSY.BTBMS.NER.bump,if_neg h.not_gt];rfl

theorem splice (d : 0 < u) (h : u < cs.length) :
    Grid.splice ds (cs ++ [dbl 0 0,R5PointAnchor.bare (cs.length+1)]) u 2 =
      Grid.splice ds cs u 2 ++ [dbl 0 0,R5PointAnchor.bare (cs.length+2+1)] := by
  rw [Grid.splice,Grid.splice,List.drop_append_of_le_length h,List.map_append,List.map_cons,List.map_cons,
    List.map_nil,Grid.new_dbl,TBMSY.BTBMS.NER.bump,if_pos d,bare h.le,List.append_assoc]

namespace Source
variable (b : Source K v z a u y x)
include b

theorem copy (n : ℕ) : let cs := (code (child x n)).columns
    (code (child x (n+1))).columns = cs ++ [dbl 0 0,R5PointAnchor.bare (cs.length+1)] ∧
    cs.length = u+2*n+2 := by
  induction n with
  | zero =>
    have c := b.block.count
    rw [b.repetition.2 0,b.repetition.1,b.length,Grid.splice,tail b.block,List.map_cons,List.map_nil,bare le_rfl]
    simp only [c,List.append_assoc,List.cons_append,List.nil_append,Nat.mul_zero,Nat.add_zero,and_self]
  | succ n ih =>
    obtain ⟨f,l⟩ := ih
    have h : u < (code (child x n)).columns.length := by omega
    have g := congrArg List.length f
    rw [List.length_append,List.length_cons,List.length_cons,List.length_nil] at g
    constructor
    · have e := b.repetition.2 (n+1)
      have d := b.repetition.2 n
      rw [b.length,f,splice b.block.pos h] at e
      rw [b.length] at d
      rw [← d] at e;rw [g];exact e
    omega

theorem count (n : ℕ) : (code (child x n)).columns.length = u+2*n+2 := (b.copy n).2

theorem col_at (n : ℕ) : (code (child x n)).columns[u+2*n]? = some (dbl 0 0) ∧
    (code (child x n)).columns[u+2*n+1]? = some (R5PointAnchor.bare (u+2*n+1)) := by
  cases n with
  | zero =>
    rw [b.repetition.1,Nat.mul_zero,Nat.add_zero];exact ⟨b.block.col,b.block.last⟩
  | succ n =>
    have k : u+2*(n+1) = (code (child x n)).columns.length := by rw [b.count];omega
    rw [(b.copy n).1,k,List.getElem?_append_right le_rfl,Nat.sub_self,
      List.getElem?_append_right (Nat.le_add_right _ 1),Nat.add_sub_cancel_left];exact ⟨rfl,rfl⟩

end Source
end
end R5Series.Figure.Gate.Cycle
