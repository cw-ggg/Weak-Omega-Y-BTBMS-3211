import OneY.PairPTO.Shallow
import R5ZChainHZYShared
import R5PointWeakSteps

/-! 复制次数从零开始。每族均为原生生成域内的项。 -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
namespace R5ZYLiftPosition
open OneY.PairPTO.Native OneY.Numeric
open OmegaY.PTO (child root rho)
open OmegaY.Normalization.Bridge (read)
noncomputable section

def one (n : ℕ) : GeneratedExpr := ⟨power 2 n,3,.single _ _⟩
def weak (n : ℕ) : OmegaY.Expansion.Dynamics.GeneratedExpr := child (root 2) n
abbrev a (n : ℕ) := (one n).val.values
abbrev b (n : ℕ) := (weak n).val.val

theorem sizes (n : ℕ) : (a n).length = n+1 ∧ (b n).length = n+1 := by
  refine ⟨power_length 2 n,?_⟩
  have h := R5PointWeak.child_width (s:=root 2) (u:=[]) (t:=4) (a:=0) rfl (by decide) (by cbv) n
  simpa [b,weak,Nat.add_comm] using h

theorem nested {i j : ℕ} (le : i ≤ j) : a i <+: a j ∧ b i <+: b j := by
  refine ⟨List.prefix_iff_eq_take.mpr ?_,OmegaY.Expansion.Dynamics.next_prefix _ le⟩
  exact (expandValues_nested_take _ (ZeroY.Expr.seed 3).legal le).symm

theorem increasing : StrictMono a ∧ StrictMono b ∧ StrictMono (fun n => rho (weak n)) ∧
    (⨆ n, rho (weak n)) = rho (root 2) := by
  refine ⟨?_,?_,R5PointWeak.children (u:=[]) (t:=4) rfl (by decide)⟩
  · intro i j lt
    refine lt_of_le_of_ne (le_of_not_gt (nested lt.le).1.le) fun h => ?_
    have q := congrArg List.length h
    rw [(sizes i).1,(sizes j).1] at q;omega
  intro i j lt
  refine lt_of_le_of_ne (le_of_not_gt (nested lt.le).2.le) fun h => ?_
  have q := congrArg List.length h
  rw [(sizes i).2,(sizes j).2] at q;omega

theorem small : a 0 = [1] ∧ b 0 = [1] ∧ a 1 = [1,3] ∧ b 1 = [1,3] := by
  refine ⟨expandValues_zero _ (ZeroY.Expr.seed 3).legal,
    OmegaY.Expansion.Dynamics.next_zero (root 2).val,?_,?_⟩
  · exact congrArg ZeroY.Expr.values (expand_seed_succ 2)
  exact congrArg Subtype.val (OmegaY.Expansion.Dynamics.seed_step 1)

theorem second : a 2 = [1,3,9] ∧ b 2 = [1,3,10] :=
  ⟨R5ZChain.HZY.one_four,R5ZChain.HZY.weak_four⟩

theorem split {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) :
    ∃ u v, a i = 1::3::9::u ∧ b j = 1::3::10::v ∧ u.length = i-2 ∧ v.length = j-2 := by
  obtain ⟨u,h⟩ := (nested hi).1
  obtain ⟨v,k⟩ := (nested hj).2
  rw [second.1] at h
  rw [second.2] at k
  have s := (sizes i).1
  have t := (sizes j).2
  rw [←h,List.length_append] at s
  rw [←k,List.length_append] at t
  simp only [List.length_cons,List.length_nil] at s t
  exact ⟨u,v,h.symm,k.symm,by omega,by omega⟩

/-- 任意 1-Y 支甚至低于弱侧的第二支。比较的是原数字字典序。 -/
theorem separated (i : ℕ) {j : ℕ} (hj : 2 ≤ j) : a i < b j := by
  rcases le_total i 2 with l|l
  · exact lt_of_le_of_lt (increasing.1.monotone l) (lt_of_lt_of_le
      (show a 2 < b 2 by rw [second.1,second.2];decide) (increasing.2.1.monotone hj))
  obtain ⟨_,_,h,k,_⟩ := split l hj
  rw [h,k];exact List.Lex.cons (.cons (.rel (by decide)))

theorem same_iff (n : ℕ) : a n = b n ↔ n ≤ 1 := by
  rcases le_or_gt n 1 with le|gt
  · have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl|rfl
    · rw [small.1,small.2.1];simp
    rw [small.2.2.1,small.2.2.2];simp
  exact iff_of_false (separated n gt).ne gt.not_ge

theorem one_strict {i j : ℕ} (h : i < j) : GeneratedLt (one i) (one j) := by
  apply exprLt_of_strictDescent
  apply (expand_reaches_earlier (ZeroY.Expr.seed 3) h.le).eq_or_strictDescent.resolve_left
  intro e
  exact (increasing.1 h).ne (congrArg ZeroY.Expr.values e)

theorem to_one {x y : List ℕ} (h : x < y) : ZeroY.SeqLt x y := by
  induction h with
  | nil => exact .nil _ _
  | rel r => exact .head r
  | cons _ ih => exact .tail _ ih

/-- 不能将整个空档内的弱侧词当成原字标准 1-Y。 -/
theorem gap {s : ZeroY.Expr} (lo : [1,3,10] ≤ s.values) (hi : s.values < [1,4]) :
    ¬ Generated s := by
  intro g
  have lt : GeneratedLt ⟨s,g⟩ ⟨ZeroY.Expr.seed 3,3,.refl _⟩ := to_one hi
  have d := (generated_exprLt_iff OneY.Normalization.wf _ _).mp lt
  have p : ExpansionPath (ZeroY.Expr.seed 3) s := path_of_strictDescent d
  rcases p.eq_or_first_step with e|⟨t,⟨⟨i,rfl⟩,_⟩,q⟩
  · rw [e] at hi;exact lt_irrefl _ hi
  have l := separated i (le_refl 2)
  rw [second.2] at l
  have u : ZeroY.ExprLt (expand (ZeroY.Expr.seed 3) i) s := to_one (l.trans_le lo)
  rcases q.eq_or_strictDescent with e|h
  · rw [e] at u;exact ZeroY.exprLt_irrefl _ u
  exact ZeroY.SeqLt.asymm u (exprLt_of_strictDescent h)

/-- 从任一弱侧真子项开始，每个再展开都已相同，但其原字未必是 1-Y 标准词。 -/
theorem after (n : ℕ) : OmegaY.Normalization.Bridge.Shared (weak n).val ∧
    (Generated (read (weak n).val) ↔ n ≤ 1) := by
  have hi : b n < [1,4] := OmegaY.Expansion.Dynamics.next_lex (s:=(root 2).val) (by decide) n
  refine ⟨OmegaY.Normalization.Low.low_shared _
    ((OmegaY.Normalization.Bridge.small_standard _ (weak n).property).mpr hi),?_,?_⟩
  · intro g;by_contra! e
    have l := increasing.2.1.monotone (show 2 ≤ n by omega)
    rw [second.2] at l
    exact gap l hi g
  intro h
  rw [show read (weak n).val = (one n).val from ZeroY.Expr.ext ((same_iff n).mpr h).symm]
  exact (one n).property
end
end R5ZYLiftPosition
