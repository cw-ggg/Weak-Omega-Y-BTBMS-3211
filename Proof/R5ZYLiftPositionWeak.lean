import R5ZYLiftPositionPower
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000
namespace R5ZYLiftPosition
open OmegaY OmegaY.Canonical OmegaY.Expansion Dynamics
open OmegaY.Normalization.Scale Table R5Series R5ZChain
noncomputable section

/-- 在弱标准词域按原字典序比较父项，其下的所有再展开都逐字相同。 -/
theorem first_parent : (∀ s : GeneratedExpr, s.val.val < [1,4] →
    Normalization.Bridge.Shared s.val) ∧ ¬ Normalization.Bridge.SameStep (seed 2) := by
  refine ⟨fun s h => Normalization.Low.low_shared _
    ((Normalization.Bridge.small_standard _ s.property).mpr h),fun e => ?_⟩
  exact (same_iff 2).not.mpr (by decide) (e 2).symm

/-- 对所有种子，弱侧子项的列恰好饱和到上一指数的单地址。 -/
theorem saturated (k n : ℕ) : (board (PTO.child (PTO.root (k+1)) n)).Full (n+1) k := by
  rw [native _ (base_size (k+1)) (base_peak (k+1))]
  intro h i j l
  exact ⟨fun v => ⟨Table.lt v,loc v,diag_top (base_peak (k+1)) v (Nat.zero_le _)⟩,
    fun ⟨t,u,w⟩ => Table.lower (diag_all (base_peak (k+1)) t (Nat.le_of_lt_succ l)) u w⟩

theorem full_unique {A B : Table} {k n : ℕ} (p : A.Full n k) (q : B.Full n k)
    (r : A.n = n) (s : B.n = n) : A = B := by
  suffices ∀ j ≤ n, Same A B j from (this n le_rfl).eq r s
  intro j t
  induction j with
  | zero => intro _ _ _ l;omega
  | succ j ih =>
    have v := ih (by omega)
    apply v.column
    intro h i _
    change A h i j ↔ B h i j
    rw [p t,q t,max_congr v le_rfl]

/-- 不用展开程序作为数值递推的输入。任取满表和满足逐地址递推的权。 -/
theorem weak_values {k n : ℕ} {A : Table} {W : Weight} (f : A.Full (n+1) k)
    (z : A.n = n+1) (w : Law A W n) :
    (PTO.child (PTO.root (k+1)) n).val.val =
      (List.range (n+1)).map (fun j => R5ZChain.fee W (col A j) + 1) := by
  let u := PTO.child (PTO.root (k+1)) n
  have l : (board u).n = n+1 := by
    rw [show board u = _ from native _ (base_size (k+1)) (base_peak (k+1)) n,term_n]
    simp [border,Nat.add_comm]
  obtain rfl := full_unique f (saturated k n) z l
  have m : u.val.val.length = n+1 := by rw [R5Series.board,code_n] at l;exact l
  apply List.ext_getElem
  · simpa using m
  intro j v _
  change j < u.val.val.length at v
  rw [List.getElem_map,List.getElem_range]
  cases j with
  | zero =>
    rw [empty_fee]
    rcases u.val.property with t|⟨xs,t,_⟩
    · rw [t] at v;contradiction
    change u.val.val[0] = _
    simp [t]
  | succ j => exact (actual_fee (Nat.succ_pos _) v (List.getElem?_eq_getElem v) w (by omega)).symm

theorem weak_formula (n : ℕ) : ∃ A : Table, ∃ W : Weight, A.n = n+1 ∧
    A.Full (n+1) 1 ∧ Law A W n ∧ b n =
      (List.range (n+1)).map (fun j => R5ZChain.fee W (col A j) + 1) := by
  obtain ⟨A,h,_,f⟩ := full_exists (n+1) 1
  obtain ⟨W,w⟩ := R5ZChain.supply A n
  exact ⟨A,W,h,f,w,weak_values f h w⟩

/-- 行号以有限 Cantor 系数从低位到高位列出，左端点以物理列号和数组下标列出。 -/
def traceCol (c : Canonical.Column) := c.toList.map fun t => (t.row.toList,t.value,t.left)

theorem physical : (diagram (weak 2).val).toList.map traceCol =
    [[([],0,none),([1],1,none)],
     [([],0,none),([1],3,some ⟨0,0⟩),([2],2,some ⟨0,1⟩),([0,1],1,some ⟨0,1⟩)],
     [([],0,none),([1],10,some ⟨1,0⟩),([2],7,some ⟨1,1⟩),([3],5,some ⟨1,2⟩),
      ([0,1],3,some ⟨1,2⟩),([1,1],2,some ⟨1,3⟩),([0,2],1,some ⟨1,3⟩)]] := by
  have e := next_diagram_run (seed 2) 2
  change expandDiagram [1,4] 2 = .ok (diagram (weak 2).val) at e
  apply Except.ok.inj (ε:=Expansion.Error)
  rw [←show (expandDiagram [1,4] 2).map (fun m => m.toList.map traceCol) =
    .ok ((diagram (weak 2).val).toList.map traceCol) by rw [e];rfl]
  cbv
end
end R5ZYLiftPosition
