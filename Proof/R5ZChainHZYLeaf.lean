import R5ZChainHZYShift
import R5ZChainHZYFamily
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
namespace R5ZChain.HZY.Blocks
open OmegaY.Expansion Dynamics OmegaY.Normalization Scale Scale.Table
open OmegaY.PTO (child rho)
noncomputable section

theorem header (n i : ℕ) : (child (left n) i).val.val.take (8+n*3) = sequence 0 n := by
  have f : Dynamics.take (child (left n) i).val (8+n*3) = Dynamics.take (left n).val (8+n*3) := by
    apply code_injective;rw [code_take,code_take,← R5Series.board,board_eq];exact R5Series.term_cut _ _ le_rfl
  have g : (sequence 0 n).length = 8+n*3 := by rw [← formula];exact width 0 n
  change (Dynamics.take (child (left n) i).val (8+n*3)).val = _
  rw [f];change (left n).val.val.take _ = _;rw [left_word,← g,List.take_left]

theorem zero (n : ℕ) : (child (left n) 0).val.val = sequence 0 n := by
  have e := header n 0;rw [List.take_of_length_le (by rw [left,child_length];simp)] at e;exact e

theorem recurrence (n i : ℕ) : (child (left n) (i+1)).val.val = sequence 0 n ++
    ((child (left n) i).val.val.drop 4).map (·+(20+19*n)) := by
  conv => lhs;rw [← List.take_append_drop (8+n*3) (child (left n) (i+1)).val.val,header]
  congr 1
  apply List.ext_getElem (by rw [List.length_drop,List.length_map,List.length_drop,left,child_length,
    child_length,Nat.succ_mul];omega)
  intro j h k
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem h,← List.getElem?_eq_getElem k,List.getElem?_drop,List.getElem?_map,
    List.getElem?_drop,show 8+n*3+j = 4+j+(4+n*3) by omega]
  rw [List.length_map,List.length_drop] at k
  exact read (by omega) (by omega)

theorem leaf (i : ℕ) : (child (left 0) (i+1)).val.val = Z ++
    ((child (left 0) i).val.val.drop 4).map (·+20) := recurrence 0 i

theorem changed : (child (right 0) 1).val.val = Z ++ [23,28,41,54] := by
  apply next_eq_of_run;rw [zero_words.2.2.1]
  change expand [1,3,8,9,2,5,13,21,24] 1 = .ok [1,3,8,9,2,5,13,21,23,28,41,54]
  cbv

theorem cofinal (n k : ℕ) (h : k ≤ 1) :
    (⨆ i, rho (child (slice n k h) i)) = rho (slice n k h) := by
  simp only [← R5Series.core,physical];exact (R5Series.wt_limit (lvl n k h).peak (size _ _ _) (by decide)).symm
end
end R5ZChain.HZY.Blocks
