import R5ZFeeBoundaryEdge
/-! 公用相对首败。原表以整棵底树的实记录为前件，试写只查首差处的早同列对。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {q d j n : ℕ} {g : Addr} {word u v : Expr}

theorem split (o : A.Ordered) (w : FirstFrom A 2 q d j) (b : A g q (q+d)) (p : publicAt A q) :
    TreeOrder A ↔ Edge A q d (j+d) ∧ Suffix A (j+d) := by
  rw [edge_iff o w b p]
  constructor
  · intro t
    exact ⟨fun ⦃_ _ _⦄ l e a _ => (closed_iff o).mpr t l e a,
      fun ⦃_ _⦄ l z b e _ => t l z b e⟩
  exact fun ⟨c,s⟩ => (closed_iff o).mp (finish o c s)

variable (head : word.val.take 3 = [1,2,4]) (w : FirstFrom (code word) 2 q d j)
    (top : SlotMax (code word) (q+d) q g) (fee : secondRow < g) (pub : publicAt (code word) q)
include w top fee pub

theorem each (a : Edge (code word) q d (j+d)) (t : ActualTrial word u v q d j g n) :
    Result (code u) (code v) q d :=
  trial w top fee ((edge_iff (code_order _) w top.bit pub).mp a) t

include head

theorem boundary (a : Edge (code word) q d (j+d)) : Trials word q d j g ∧
    (Suffix (code word) (j+d) → Readable (code word) original) := by
  obtain ⟨u,v,n,t⟩ := Relative.actual_trial w top fee head pub
  refine ⟨⟨u,v,n,t,each w top fee pub a t⟩,fun s => ?_⟩
  have k := finish (code_order _) ((edge_iff (code_order _) w top.bit pub).mp a) s
  exact readable (relative head) (code_order _) (regular (relative head) (code_order _) k) k (fun _ => rfl)

theorem assembled (trees : TreeOrder (code word)) : Trials word q d j g ∧ Readable (code word) original := by
  obtain ⟨a,s⟩ := (split (code_order _) w top.bit pub).mp trees
  have t := boundary head w top fee pub a
  exact ⟨t.1,t.2 s⟩

theorem automatic (l : q+q < j+d+3) : Trials word q d j g ∧
    ((code word).n ≤ j+d+1 → Readable (code word) original) := by
  have t := boundary head w top fee pub (free l)
  exact ⟨t.1,fun n => t.2 (terminal (code_order _) n)⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary
