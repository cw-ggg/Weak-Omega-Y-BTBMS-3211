import R5ZChainHZYBound
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5000000
namespace R5ZChain.HZY.Roof
open OmegaY.Expansion Dynamics OmegaY.Normalization Scale Scale.Table
open OmegaY.PTO (child rho)
open R5Series (G minG board)
open scoped Classical
noncomputable section

def Reached (w : List ℕ) := ∃ v : GeneratedExpr, v.val.val = w

theorem small {w z t : List ℕ} {m n k : ℕ} (a : Reached z)
    (f : expand z k = .ok (w ++ [m] ++ t)) (l : 0 < n) (h : n < m) : Reached (w ++ [n]) := by
  obtain ⟨u,rfl⟩ := a
  let c := child u k
  let v : GeneratedExpr := ⟨_,c.property.take (w ++ [m]).length⟩
  have e : v.val.val = w ++ [m] := by
    change c.val.val.take _ = _
    rw [show c.val.val = _ from next_eq_of_run f,List.take_left]
  obtain ⟨y,g,b⟩ := OmegaY.PTO.lower_to e l h
  obtain ⟨j,p⟩ := v.property
  exact ⟨⟨y,j,p.trans (.of_desc b)⟩,g⟩

def base := [1,3,4,2,5,8,10]
def crest := base ++ [4,5,5]

theorem step1 : expand [1,3,4,2,5,9] 2 = .ok [1,3,4,2,5,8,11] := by cbv
theorem step2 : expand [1,3,4,2,5,8,11] 1 = .ok [1,3,4,2,5,8,10,15,20] := by cbv
theorem step3 : expand [1,3,4,2,5,8,10,5] 1 = .ok [1,3,4,2,5,8,10,4,9,14,18] := by cbv
theorem step4 : expand [1,3,4,2,5,8,10,4,6] 1 = .ok [1,3,4,2,5,8,10,4,5,8,11,13,7] := by cbv
theorem step5 : expand [1,3,4,2,5,8,10,4,5,5] 1 = .ok [1,3,4,2,5,8,10,4,5,4,5] := by cbv

theorem on_path : Reached crest := by
  have c : Reached [1,3,4,2,5,8,11] := ⟨child upper 2,next_eq_of_run (by rw [upper_word];exact step1)⟩
  have d := small c (w:=base) (k:=1) (m:=15) (t:=[20]) step2 (by decide : 0 < 5) (by decide)
  have e := small d (w:=base ++ [4]) (k:=1) (m:=9) (t:=[14,18]) (by simp only [base,List.cons_append,List.nil_append];exact step3) (by decide : 0 < 6) (by decide)
  exact small e (w:=base ++ [4,5]) (k:=1) (m:=8) (t:=[11,13,7]) (by simp only [base,List.cons_append,List.nil_append];exact step4) (by decide : 0 < 5) (by decide)

def Y := on_path.choose
theorem word : Y.val.val = crest := on_path.choose_spec

theorem once : (child Y 1).val.val = base ++ [4,5,4,5] := by
  apply next_eq_of_run;rw [word];exact step5

theorem size : (R5Series.board Y).n = 9+1 := by rw [R5Series.board,code_n,len,word];rfl

theorem nonblank : ¬ (R5Series.board Y).Blank 9 := by
  intro q
  obtain ⟨W,w⟩ := supply (R5Series.board Y) 10
  have a := actual_fee (s:=Y.val) (x:=9) (v:=5) (by decide) (by rw [len,word];decide) (by rw [word];rfl) w (by decide)
  have h : pieces (col (R5Series.board Y) 9) = ∅ := by
    ext p;rw [pieces_iff ((R5Series.board Y).fits _)];simp only [Finset.notMem_empty,iff_false];exact fun t => q t
  change fee W (col (R5Series.board Y) 9) + 1 = 5 at a;rw [fee,h,Finset.sum_empty] at a;omega

end
end R5ZChain.HZY.Roof
