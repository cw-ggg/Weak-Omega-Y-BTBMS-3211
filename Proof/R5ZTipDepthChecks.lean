import R5ZTipDepthNative
import R5ZCantorLiftThird

namespace R5ZTipDepth.Checks
open R5ZTipStruct R5ZTipCompress R5Z.Cantor.Queries R5ZHeadWF
open R5Z.Cantor.Weak (Word)
open LiftRun (yRun bRun second)
open BTBMS (Forest)
open R5ZRenameBT (least)
set_option maxRecDepth 26000
set_option maxHeartbeats 4200000

/-- 合成读写端口，只用于检验控制流。 -/
def root : Forest := .node [R5ZFan.doubleRoot,[(1,.empty),(1,.empty),(1,.empty)]]

def src (d : Word) : Port Word :=
  ⟨fun _ => some [.mk (.even ⟨0,by decide⟩ (YSide.frame.body d) []) (.mk [] [])],
    fun _ => none,Tip.k,2,fun _ _ => 2⟩

def dst : Port Forest :=
  ⟨fun _ => none,fun l => match l with
    | [.mk (.even _ b []) (.mk [] x)] =>
      if b = BT.frame.body second ∧ x = .empty then some root else none
    | _ => none,Tip.k,2,fun _ _ => 2⟩

def demo := forward (src [4,7]) dst

theorem edges : children yRun demo [4,8] = [[4,7]] ∧ children yRun demo [4,7] = [[4]] ∧
    children yRun demo [4] = [] := by
  refine ⟨by decide +kernel,?_,?_⟩
  · rw [raised (by decide +kernel) LiftRun.raisedY]; decide +kernel
  rw [raised (by decide +kernel) LiftRun.up_min]; decide +kernel

theorem stop : returns yRun demo [4,8] = [] ∧ check yRun demo [4,8] = true := by
  have a : inner demo [4,8] = [[4,7]] := by decide +kernel
  have b : ∀ n, seek yRun demo n [4] = [] := by
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      change (if yRun.stable [4] then [[4]] else (children yRun demo [4]).flatMap _) = _
      rw [edges.2.2,if_neg (by decide +kernel)];rfl
  have c : returns yRun demo [4,8] = [] := by
    rw [returns,a,List.flatMap_singleton,frontier]
    change (if yRun.stable [4,7] then [[4,7]] else (children yRun demo [4,7]).flatMap _) = _
    rw [edges.2.1,if_neg (by decide +kernel),List.flatMap_singleton]
    exact b (yRun.budget [4,7])
  exact ⟨c,by rw [check,c];rfl⟩

theorem depth : enough yRun demo 2 [4,8] = false ∧ enough yRun demo 3 [4,8] = true := by
  simp only [← Bool.not_eq_true,enough_succ,edges.1,edges.2.1,edges.2.2,List.forall_mem_singleton]
  exact ⟨by decide +kernel,by simp⟩

theorem converted : run yRun bRun demo 3 [4,8] = some root := by
  have j : run yRun bRun demo 2 [4,7] = some second :=
    LiftRun.stepY (resolve yRun bRun demo (run yRun bRun demo 1)) (run yRun bRun demo 1)
      (LiftRun.firstY (resolve yRun bRun demo (run yRun bRun demo 0)) (run yRun bRun demo 0))
  change step yRun bRun demo (run yRun bRun demo 2) _ = _
  rw [step_eq (g := fun _ => some second) (by rw [Agree,edges.1];exact List.forall_mem_singleton.mpr j)]
  decide +kernel

theorem stable_result (n : ℕ) (i : 3 ≤ n) : eval yRun bRun demo n [4,8] = some (some root) := by
  rw [eval,if_pos (more depth.2 i),grow i converted]

/-- 原始接口能把来源头原样压回。因此任意森林输入上的无条件全域下降为假。 -/
def loop := forward (src [4,8]) dst

theorem self : children yRun loop [4,8] = [[4,8]] ∧ check yRun loop [4,8] = false := by
  decide +kernel

theorem exhausted (n : ℕ) : enough yRun loop n [4,8] = false ∧
    run yRun bRun loop n [4,8] = none := by
  have h : enough yRun loop n [4,8] ≠ true := by
    induction n with
    | zero => decide +kernel
    | succ n ih => rw [ne_eq,enough_succ,self.1,List.forall_mem_singleton];exact ih
  refine ⟨Bool.eq_false_iff.mpr h,?_⟩
  cases e : run yRun bRun loop n [4,8] with
  | none => rfl
  | some => exact (h (necessary e)).elim
end R5ZTipDepth.Checks
