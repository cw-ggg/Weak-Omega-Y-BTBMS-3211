import R5ZStableCrownBTFees
import R5ZStableScanYTower
import R5ZCantorPairs

/-! 普通种子的原名表，含末裸引出的实值。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZStableLineBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZBTZone R5ZZoneBTRun
open R5ZStableBT R5ZRaiseDescBT R5ZRaisedBT
open R5TriProbe (L pairs)
open R5ZStableScanY (one)
open R5ZRenameBT (FiniteLeaves)

abbrev height (z k : ℕ) : Forest := .node (List.replicate k [(z,.empty),(z,.empty)] ++ [[(z,.empty)]])
abbrev cell (k : ℕ) : Column := [(0,height 1 k)]
abbrev head (k : ℕ) : Forest := encodeHead (L k)

theorem ne (z k : ℕ) : height z k ≠ Tree.empty := by simp [height,Tree.empty]

theorem encoded (k : ℕ) : head k = .node [doubleRoot,[(1,height 2 k)]] := by
  simp only [head,encodeHead,L,pairs,Tree.cols,List.tail_cons,List.map_cons,List.map_nil,
    treeMapCol_eq_map,Tree.map,treeMapCols_eq_map,List.map_append,List.map_replicate]
  rfl

theorem decoded (k : ℕ) : decodeHead (head k) = L k := decode_encode rfl

theorem stable_head (k : ℕ) : R5ZStableBT.stable (head k) = true := by
  rw [R5ZStableBT.stable_iff]
  refine ⟨by simp [head,encodeHead,L,Tree.cols],?_,?_,clear_succ _⟩
  · simp [encoded,Tree.cols,twice]
  rw [encoded,Tree.cols,List.tail_cons,last_iff (c:=[(1,height 2 k)]) rfl]
  rintro (a|⟨x,g,t⟩)
  · obtain ⟨_,v⟩ := tip_iff.mp a;simp at v
  obtain rfl := List.mem_singleton.mp (List.mem_of_getLast? g)
  exact bare_end 2 ((last_iff (c:=bare 2) List.getLast?_concat).mp t)

theorem strong (k : ℕ) : Strong (L k) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [R4Validity.columns];rfl
  · rw [R4Validity.columns,← List.map_tail];simp [L,Tree.cols];intro e
    have h := (R4Validity.col_nil _).mp e.symm
    contradiction
  change lowRoot ∉ [[],cell k]
  simp [lowRoot,cell,Ne.symm (ne 1 k)]

theorem real (k : ℕ) : RealHead (head k) := by
  have s : Strong (R5TriProbe.node k).val.val := strong k
  have n : doubleRoot ∉ (R5TriProbe.node k).val.val.cols := by simp [R5TriProbe.node,L,Tree.cols,doubleRoot,lowRoot]
  have e : lift (R5TriProbe.node k).val.val = head k := lift_same (R5ZStableBT.stable_iff.mp (stable_head k))
  refine ⟨⟨e ▸ lift_block ((strong_raw _).mp s).1,.inr ⟨_,s,n,e.symm⟩⟩,?_,?_⟩
  · simp [encoded,Tree.cols,bare,Ne.symm (ne 2 k)]
  simp [encoded,Tree.cols,R5ZZoneBTRun.pair,bare,lowRoot]

theorem scan_height (r k : ℕ) : scan r (height 2 k).cols = [one] := by
  have nil (p) : scan p [] = [] := by rw [unfold_scan];rfl
  induction k generalizing r with
  | zero => rw [unfold_scan];rfl
  | succ k ih =>
    rw [height,Tree.cols,List.replicate_succ,List.cons_append,unfold_scan]
    change (scan (r+1) [] ++ (scan (r+1) [] ++ [])) ++ scan (r+1) (height 2 k).cols = _
    rw [nil,ih];rfl

theorem names_head (k : ℕ) : names (head k) = [one] := by
  rw [encoded,names_eq (cs:=[[(1,height 2 k)]]) rfl,unfold_scan]
  have a : R5ZBTZone.port [(1,height 2 k)] = none := by
    cases h : R5ZBTZone.port [(1,height 2 k)] with
    | none => rfl
    | some => have t := port_iff.mp h;simp [bare,ne] at t
  rw [R5ZBTZone.step,a]
  change (scan 3 (height 2 k).cols ++ []) ++ scan 3 [] = _
  rw [scan_height,unfold_scan];rfl

theorem finite (k : ℕ) : FiniteLeaves (head k) := by
  intro a m
  obtain ⟨v,u,h⟩ := mem_atoms.mp m
  rw [names_head] at u
  obtain rfl := List.mem_singleton.mp u
  have e : R5Z.Cantor.leaves (R5Z.Cantor.BT.cnf one).term = [] := by decide +kernel
  rw [e] at h;contradiction

end R5ZStableLineBT
