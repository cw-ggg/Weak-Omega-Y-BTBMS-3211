import R5ZNestGridCols
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
namespace R5ZNestGrid
open R5Z R5Z.Fee R5Z.Fee.Pieces.Forest.Relative.Cert
open R5ZSelfWriteY (Valid cells represent)
open R5ZZoneYRun (fullHead)
open OmegaY.Normalization.Scale Table
local instance : DecidableEq Addr := fun a b => LinearOrder.toDecidableEq a b

theorem model_test : ∀ i ∈ List.range 7, test model 7 i = true := by decide +kernel

theorem valid (n : ℕ) : Valid (grid n) := by
  refine ⟨?_,exact_rows n⟩
  rw [size,List.all_eq_true]
  intro j m
  have h := List.mem_range.mp m
  have z := model_test (min j 6) (List.mem_range.mpr (by omega))
  simp only [test,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.mem_range] at z ⊢
  have e := cells_at _ _ h
  refine ⟨?_,?_⟩
  · intro p m
    rw [e] at m
    obtain ⟨⟨⟨⟨⟨v,u⟩,l,_⟩,b⟩,q⟩,k⟩ := z.1 p m
    have t := low n p.2 (by omega)
    simp only [placed,branchTest,menu,bases,t,e] at u b k ⊢
    exact ⟨⟨⟨⟨⟨v,u⟩,by omega,h⟩,b⟩,q⟩,k⟩
  intro i hi
  by_cases l : i < 6
  · have u := z.2 i (by omega)
    simpa only [domTest,e,low n i l] using u
  have t := cells_at n i (by omega)
  rw [min_eq_right (by omega)] at e t
  simp only [domTest,e,t,List.all_eq_true,decide_eq_true_eq]
  exact fun _ m _ nm => (nm m).elim

def wt : Cell → ℕ := R5ZFullWriteY.weight (LetterRun.restore (grid 1)) 6

theorem sample_weights : ∀ i ∈ List.range 7, weightCheck model wt i = true ∧ (model i).Nodup ∧
    ∀ p ∈ model i, p.2 < 6 := by decide +kernel

theorem weights (n j : ℕ) (h : j < n+6) : weightCheck (cells (grid n)) wt j = true ∧
    (cells (grid n) j).Nodup := by
  obtain ⟨c,b,k⟩ := sample_weights (min j 6) (List.mem_range.mpr (by omega))
  simp only [weightCheck,List.all_eq_true,cells_at n j h] at c ⊢
  exact ⟨fun p m => by rw [low n _ (k p m)];exact c p m,b⟩

theorem spell (n : ℕ) : (List.range (n+6)).map (fun i => ((model (min i 6)).map wt).sum + 1) =
    fullHead (head n) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [show n+1+6 = (n+6).succ by omega,List.range_succ,List.map_append,ih,List.map_singleton,
      min_eq_right (by omega),show ((model 6).map wt).sum + 1 = 28 by decide +kernel,
      fullHead,fullHead,head,head,List.replicate_succ'];rfl

theorem decoded (n : ℕ) : LetterRun.decode (grid n) = fullHead (head n) := by
  obtain ⟨s,e,b,l,_⟩ := represent (valid n)
  rw [size] at l
  have a : cells (grid n) 0 = [] := by rw [low _ _ (by decide)];rfl
  rw [←e,digits b ((code_n _).symm.trans l) (weights n) a,←spell]
  apply List.map_congr_left
  intro i m;rw [cells_at n i (List.mem_range.mp m)]
end R5ZNestGrid
