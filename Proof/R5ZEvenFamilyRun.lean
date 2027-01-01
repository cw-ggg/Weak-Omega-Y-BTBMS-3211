import R5ZEvenFamilyDomain
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace R5ZEvenFamily
open R5Z R5Z.Fee R5Z.Outer R5ZStableScanY R5ZStableEntryY
open R5Z.Fee.Pieces.Forest.Relative.Cert (bit)
open R5ZEvenBT (weakTrees)
open R5ZZoneYRun (fullHead)
open R5Series.Figure.Affine (num)
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
variable {s : Expr} {n i : ℕ}

theorem at_high (l : 4 ≤ i) (u : i < n+4) : grid n i = colAt 4 := by
  rw [grid,if_pos u,capped,min_eq_right l]

theorem doubles (b : (code s).bit = bit (grid n)) (l : 4 ≤ i) (u : i < n+4) :
    cell s.val i 2 = some secondRow ∧ cell s.val i 3 = some secondRow := by
  have a (j : ℕ) (m : (secondRow,j) ∈ colAt 4)
      (v : ∀ p ∈ colAt 4, p.2 = j → p.1 ≤ secondRow) : cell s.val i j = some secondRow := by
    apply Letter.slot_unique (slot s i j)
    rw [Letter.Slot,b]; unfold Pieces.Forest.Relative.Cert.bit
    simp only [at_high l u]
    exact ⟨m,fun g t => v (g,j) t rfl⟩
  constructor <;> apply a <;> decide +kernel

theorem all_leaves (n : ℕ) : (List.range' 4 n).mapM (leaf (original n)) =
    some (List.replicate n evenTree) := by
  obtain ⟨s,e,b,_⟩ := native n
  have h (j) (m : j ∈ List.range' 4 n) : leaf (original n) j = some evenTree := by
    obtain ⟨l,u⟩ := List.mem_range'_1.mp m
    have k : j < n+4 := by omega
    have c := doubles b l k
    rw [e] at c
    rw [leaf,if_pos ⟨(leaf_span l k).1,(leaf_span l k).2,c⟩]
  have v := R5ZFullReadY.map_some (u:=fun _ => evenTree) h
  rw [List.map_const',List.length_range'] at v
  exact v

theorem run (n : ℕ) : readMany (head n) = some (weakTrees n) := by
  unfold readMany
  have e : fullHead (head n) = original n := rfl
  simp only [e,visible,show (head n).head? = some 4 from rfl,show num (original n) 3 = 8 from rfl,
    span,cut,length,beq_self_eq_true,Bool.and_self,guard,if_true,Nat.add_sub_cancel,
    Option.bind_eq_bind,Option.pure_def,Option.bind_some,all_leaves,
    show amount (original n) 3 = some (0,0) from rfl,grouped]
end R5ZEvenFamily
