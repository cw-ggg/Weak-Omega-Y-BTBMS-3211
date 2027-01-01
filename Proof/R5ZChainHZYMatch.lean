import R5ZChainHZYCopy
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZChain.HZY.Roof
open OmegaY.Expansion Dynamics OmegaY.Normalization Scale Scale.Table
open OmegaY.PTO (child rho)
open R5ZChain.RankBridge R5Series.Figure
open R5Global.Layers hiding pair
open R5TriProbe (R)
open scoped Classical
noncomputable section

theorem digits {n i : ℕ} (a : 7 ≤ i) (b : i < (child Y n).val.val.length) :
    (child Y (n+1)).val.val[i+2]? = (child Y n).val.val[i]? := by
  have l : i+2 < (child Y (n+1)).val.val.length := by rw [count] at b ⊢;omega
  obtain ⟨W,w⟩ := supply (M (n+1)) (M (n+1)).n
  have p : i < (M n).n := by rw [← move,R5Series.board,code_n];exact b
  have t := costs a p w
  have r : Same (M n) (M (n+1)) (M n).n := by
    rw [M,R5Series.term_n,← R5Series.term_head pk n];exact take_same _ _
  have f : (M n).n+2 = (M (n+1)).n := by rw [M,M,R5Series.term_n,R5Series.term_n,border,border,Nat.succ_mul];omega
  have w' := w.same r (by omega)
  rw [← move,← move,R5Series.board,R5Series.board] at t
  rw [← move,R5Series.board] at w w'
  have u := actual_fee (s:=(child Y (n+1)).val) (by omega : 0 < i+2) l (List.getElem?_eq_getElem l) w
    (by rw [code_n];exact l.le)
  have v := actual_fee (s:=(child Y n).val) (by omega : 0 < i) b (List.getElem?_eq_getElem b) w'
    (by rw [code_n];exact b.le)
  rw [List.getElem?_eq_getElem l,List.getElem?_eq_getElem b,← u,← v,t]

theorem first (n : ℕ) : (child Y n).val.val.take 9 = base ++ [4,5] := by
  have f : Dynamics.take (child Y n).val 9 = Dynamics.take Y.val 9 := by
    apply code_injective;rw [code_take,code_take,← R5Series.board,move];exact R5Series.term_cut _ _ le_rfl
  change (Dynamics.take (child Y n).val 9).val = _;rw [f];change Y.val.val.take 9 = _;rw [word];rfl

theorem recurrence (n : ℕ) : (child Y (n+1)).val.val = base ++ [4,5] ++ ((child Y n).val.val.drop 7) := by
  conv => lhs;rw [← List.take_append_drop 9 (child Y (n+1)).val.val,first]
  congr 1
  apply List.ext_getElem (by rw [List.length_drop,List.length_drop,count,count];omega)
  intro i h g
  rw [List.getElem_drop,List.getElem_drop]
  rw [List.length_drop] at g
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem,← List.getElem?_eq_getElem,show 9+i = 7+i+2 by omega]
  exact digits (by omega) (by omega)

theorem series (n : ℕ) : (child Y n).val.val = (pair (n+1)).1 := by
  rw [pair_word]
  induction n with
  | zero =>
    have f := first 0;rw [List.take_of_length_le (by rw [count])] at f;exact f
  | succ n ih =>
    rw [recurrence,ih,List.drop_append_of_le_length (by decide),List.drop_eq_nil_of_le (by decide),
      List.nil_append,List.replicate_succ (n:=n+1),List.flatten_cons,List.append_assoc];rfl

theorem equal_child (n : ℕ) : rho (child Y n) = R (R5PointAnchor.child X n) := by
  obtain ⟨v,x,e,f,h⟩ := matched n
  have a : child Y n = v := Subtype.ext (Subtype.ext ((series n).trans e.symm))
  have b : R5PointAnchor.child X n = x := Subtype.ext (Subtype.ext f.symm)
  rw [a,b,h]

theorem equal : rho Y = R X := by
  rw [← R5Series.core,R5Series.wt_limit pk size (by decide),R5PointAnchor.rank_limit live]
  apply congrArg iSup;funext n;rw [← R5Series.native _ size,R5Series.core,equal_child]
end
end R5ZChain.HZY.Roof
