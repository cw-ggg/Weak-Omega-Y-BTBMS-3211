import R5ZCantorLiftSelfNative
/-! The odd single-branch readers can move down either a high or a low edge. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
namespace R5Z.Cantor.Queries.LiftRun.Self
open R5ZTipStruct (Tree Tip Packet)
open R5ZSelfReadY (original w forestY forestB shape)
open R5ZSelfPassBT (H B₀)
open R5ZFullReadY (tower tower_succ)
variable {X : Type} [SizeOf X]

def depth : List (Tree X) → ℕ :=
  WellFounded.fix (measure (sizeOf (α := List (Tree X)))).wf (C := fun _ => ℕ)
    fun ts recurse => match ts with
      | [.mk (.odd _ _ hs) (.mk ls _)] =>
        max (recurse hs (by
          change sizeOf hs < sizeOf _
          rw [List.cons.sizeOf_spec,Tree.mk.sizeOf_spec,Tip.odd.sizeOf_spec];omega))
          (recurse ls (by
            change sizeOf ls < sizeOf _
            rw [List.cons.sizeOf_spec,Tree.mk.sizeOf_spec,Packet.mk.sizeOf_spec];omega)) + 1
      | _ => 0

theorem nil : depth ([] : List (Tree X)) = 0 := by rw [depth,WellFounded.fix_eq]

theorem cons (k : ℕ) (c : List (ℕ × Packet X)) (h l : List (Tree X)) (v : X) :
    depth [.mk (.odd k c h) (.mk l v)] = max (depth h) (depth l) + 1 := by
  rw [depth,WellFounded.fix_eq]

theorem spine (x y : X) (n k i : ℕ) : depth (tower x y n k i) = k := by
  induction k generalizing i with
  | zero => exact nil
  | succ k ih => rw [tower_succ,cons,nil,ih,Nat.max_zero]

theorem branched (x y : X) : depth [shape x y] = 4 := by
  simp only [shape,cons,nil];rfl

theorem budgets : depth forestY = 4 ∧ depth forestB = 4 := ⟨branched _ _,branched _ _⟩
end R5Z.Cantor.Queries.LiftRun.Self
