import R5ZEvenFamilyReject
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
namespace R5ZEvenFamily
open R5Z R5Z.Fee R5Z.Fee.Pieces.Forest.Relative.Cert
open OmegaY.Normalization.Scale Table
open OmegaY.Normalization.Scale.Machine (Col Sheet Records)
local instance : DecidableEq Addr := fun a b => LinearOrder.toDecidableEq a b
open OmegaY.Expansion.Dynamics (Expr)

/-- 每一高列完全重复同一组实格，未向前一个同胞取格。 -/
def colAt : ℕ → Col
  | 0 => []
  | 1 => [(ground,0)]
  | 2 => base
  | 3 => (publicRow,2) :: low 2 ++ base
  | _+4 => low 3 ++ low 2 ++ base

def grid (n j : ℕ) : Col := if j < n+4 then colAt j else []
def sheet (n : ℕ) : Sheet := ⟨n+4,grid n⟩

def wt (p : Cell) : ℕ := if p.1 = ground then [1,1,2,4][p.2]?.getD 1 else
  if p.1 = secondRow ∧ p.2 = 3 then 2 else 1

theorem capped (j : ℕ) : colAt j = colAt (min j 4) := by
  rcases le_or_gt j 4 with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h.le]
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h.le
  rw [e,Nat.add_comm];rfl

theorem low_col (n : ℕ) {i : ℕ} (p : i < 4) : grid n i = colAt i := if_pos (by omega)

theorem valid (n j : ℕ) : test (grid n) (n+4) j := by
  by_cases h : j < n+4
  · have a : ∀ i ∈ List.range 5, test colAt 5 i = true := by decide +kernel
    have z := a (min j 4) (List.mem_range.mpr (by omega))
    simp only [test,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.mem_range] at z ⊢
    have e : grid n j = colAt (min j 4) := (if_pos h).trans (capped j)
    refine ⟨?_,?_⟩
    · intro p m
      rw [e] at m
      obtain ⟨⟨⟨⟨⟨v,u⟩,l,_⟩,b⟩,q⟩,k⟩ := z.1 p m
      have t := low_col n (i:=p.2) (by omega)
      simp only [placed,branchTest,menu,bases,t,e] at u b k ⊢
      exact ⟨⟨⟨⟨⟨v,u⟩,by omega,h⟩,b⟩,q⟩,k⟩
    intro i hi
    have t : grid n i = colAt i := if_pos (by omega)
    by_cases l : i < 4
    · have u := z.2 i (by omega)
      simpa only [domTest,e,t] using u
    have b : colAt (min j 4) = colAt i := by rw [capped i,min_eq_right (by omega),min_eq_right (by omega)]
    simp only [domTest,e,b,t,List.all_eq_true,decide_eq_true_eq]
    exact fun _ m _ nm => (nm m).elim
  simp [test,domTest,grid,h]

theorem weights (n j : ℕ) (h : j < n+4) : weightCheck (grid n) wt j = true ∧ (grid n j).Nodup := by
  have a : ∀ i ∈ List.range 5, weightCheck colAt wt i = true ∧ (colAt i).Nodup ∧
      ∀ p ∈ colAt i, p.2 < 4 := by decide +kernel
  obtain ⟨c,b,k⟩ := a (min j 4) (List.mem_range.mpr (by omega))
  have e : grid n j = colAt (min j 4) := (if_pos h).trans (capped j)
  simp only [weightCheck,List.all_eq_true,e] at c ⊢
  exact ⟨fun p m => by rw [low_col n (k p m)];exact c p m,b⟩

theorem spell (n : ℕ) : (List.range (n+4)).map (fun i => ((grid n i).map wt).sum + 1) = original n := by
  have e : (List.range (n+4)).map (fun i => ((grid n i).map wt).sum + 1) =
      (List.range (n+4)).map (fun i => ((colAt i).map wt).sum + 1) := by
    apply List.map_congr_left
    intro i m; rw [grid,if_pos (List.mem_range.mp m)]
  rw [e];clear e
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n+1+4 = (n+4).succ by omega,List.range_succ,List.map_append,ih,original,original,
      R5ZZoneYRun.fullHead,R5ZZoneYRun.fullHead,head,head,List.replicate_succ'];rfl

theorem native (n : ℕ) : ∃ s : Expr, s.val = original n ∧ (code s).bit = bit (grid n) ∧
    Records (code s) (sheet n) := by
  obtain ⟨T,t,b,o⟩ := verified (valid n)
  obtain ⟨s,rfl⟩ := o.represent
  refine ⟨s,(digits t ((code_n _).symm.trans b) (weights n) rfl).trans (spell n),t,b.symm,?_⟩
  intro j _ g i;rw [t];rfl
end R5ZEvenFamily
