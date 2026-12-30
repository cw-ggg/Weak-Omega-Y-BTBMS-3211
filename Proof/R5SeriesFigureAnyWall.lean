import R5SeriesFigureAnyRun

/-! 若一个位置所有入边的源都早于 i，则该位置的原数不大于第 i 个原数。 -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace R5Series.Figure.All
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr)
open Affine (num num_take)
variable {s : Expr} {p q : Data} {K j i n m r : ℕ}

theorem le_of_dom (w : i < len s) (l : 0 < i) (b : Expr) (e : len b = i+1)
    (a : Same (code b) (code s) i) (h : Dom (col (code b) i) (col (code s) i) i) :
    num b.val i ≤ num s.val i := by
  let t := OmegaY.Expansion.Dynamics.take s (i+1)
  have size : len t = i+1 := by
    change (s.val.take _).length = _;rw [List.length_take,min_eq_left w]
  have u : Same (code t) (code s) (i+1) := by unfold t;rw [code_take];exact take_same _ _
  have eq : num t.val i = num s.val i := num_take _ (Nat.lt_succ_self _)
  rw [← eq]
  have d : Dom (col (code b) i) (col (code t) i) i := by rw [u.colEq (Nat.lt_succ_self _)];exact h
  have v := a.trans (u.symm.restrict (Nat.le_succ _))
  clear h a u eq w
  obtain ⟨g,z,n,k,f⟩ := Digit.Adjacent.split size l
  rw [f,← k] at v d ⊢
  obtain ⟨m,c⟩ := repr_last z (code b) (by rw [code_n,e,k]) (v.trans (snoc_pre z _)) (code_order _)
  have y := code_injective c
  rw [c] at d
  have t : m ≤ n := le_of_not_gt (fun o => (snoc_strict z o).not_ge d)
  rw [y,num,num]
  change (g.val ++ [m+1])[g.val.length]?.getD 0 ≤ (g.val ++ [n+1])[g.val.length]?.getD 0
  rw [List.getElem?_concat_length,List.getElem?_concat_length];exact Nat.succ_le_succ t

theorem wall (w : j < len s) (l : 0 < i) (v : i < j)
    (a : ∀ {g k}, code s g k j → k < i) : num s.val j ≤ num s.val i := by
  let U := col (code s) j
  have h : Fits (code s) i U :=
    ⟨fun ⦃_ _⦄ b => ⟨loc b,a b⟩,((code s).fits j).branch,((code s).fits j).lower,
      ((code s).fits j).finite,((code s).fits j).localOrder⟩
  have b := (code_order s).put h (fun _ u => code_order _ (u.trans v))
  obtain ⟨t,e⟩ := b.represent
  have r : len t = i+1 := by rw [← code_n,← e,put_n]
  have u : Same (code t) (code s) i := by rw [← e];exact put_same _
  have d : col (code t) i = U := by rw [← e];exact column_eq fun _ _ => put_last _
  have g := le_of_dom (v.trans w) l t r u (by rw [d];exact code_order _ v)
  let y := OmegaY.Expansion.Dynamics.take s (j+1)
  have size : len y = j+1 := by
    change (s.val.take _).length = _;rw [List.length_take,min_eq_left w]
  have h' : Same (code y) (code s) (j+1) := by unfold y;rw [code_take];exact take_same _ _
  have twist : Twin (code t) (code y) i j := by
    refine ⟨u.trans (h'.symm.restrict (by omega)),?_⟩
    intro g k
    rw [h' (Nat.lt_succ_self _)]
    change col (code t) i g k ↔ U g k
    rw [d]
  rw [Affine.twin r size l v.le twist] at g
  exact (num_take s.val (Nat.lt_succ_self j)).symm.trans_le g

/-- 从右往左第一次遇到严格较小的数，差值至少二。 -/
def Gap (s : List ℕ) (j : ℕ) := ∃ i, i < j ∧ num s i + 2 ≤ num s j ∧
  ∀ k, i < k → k < j → num s j ≤ num s k

theorem gap (a : Good K p) (l : 2 ≤ i) (w : i < width p) : Gap p.1 (i+2) := by
  have v := (column a l w).1
  refine ⟨first p.2 i+2,by omega,?_,?_⟩
  · rw [formula a l w,Digit.jump];omega
  obtain ⟨y,z,rfl,t⟩ := a
  obtain ⟨r,m,q,_,_,e⟩ := t.atCol l w
  rw [left_dbl (p:=raw y z) e]
  intro k h b
  apply wall (s:=y.val) (by rw [← code_n];change i+2 < (board y).n;rw [t.len];exact Nat.add_lt_add_right w _)
    (by omega) b
  intro g x e
  have u := q.order
  rcases q.limit e with ⟨_,f⟩|⟨_,f⟩ <;> omega

end R5Series.Figure.All
