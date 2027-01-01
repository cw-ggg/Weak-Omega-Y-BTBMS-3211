import R5ZHistRunBorder
/-! 主接口。相邻两次仅核对删冠同胞、原内价先序和入场冠的同出口。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {A : Stack} {b : Column} {D E : Forest} {U : List Patch} {r : ColAddr}

structure Adjacent (A : Stack) (b : Column) (t u : Patch) : Prop where
  sibling : SiblingAfter A.length b t
  frame : Framed (anchor A.length u+1) (area A.length u)
  old : AtCrown A b u

theorem physical_chain (h : Host A b) (f : Finished A b D U) (p : U.IsChain (Adjacent A b)) :
    U.IsChain (Following A b) := by
  rw [List.isChain_iff_getElem] at p ⊢
  intro i y
  have m := List.getElem_mem (show i < U.length by omega)
  have n := List.getElem_mem y
  obtain ⟨w,_,_,o⟩ := f.trace.each _ m
  obtain ⟨v,d,_⟩ := f.trace.each _ n
  exact ⟨border h w o.fit (p _ y).sibling,actual_within v d.fit (p _ y).frame,(p _ y).old⟩

/-- 一般入场表仅检查物理局部条件。`D` 不须取自标准表。 -/
theorem actual_inverse (h : Start A b D) (run : execute A b D = some U) (q : ∀ t ∈ U, Check A b t)
    (cost : ∀ t ∈ U, Prices A.length t.new) (next : U.IsChain (Adjacent A b))
    (entrance : ∀ t T, U = t::T → Initial A b D t.fee ∧ AtCrown A b t) :
    Finished A b D U ∧ ∀ t ∈ U, Returns A b D (log A.length U) t.new := by
  have f := complete h run q
  exact ⟨f,inverse h run q cost (physical_chain h.host f next) entrance⟩

/-- 标准入口只在每件附高的第一实列查宿主两裸上界，无需首轮的两项旧比较。 -/
theorem actual_native (std : IsStd E) (st : StackAt E r A) (get : E.colAt r = some b)
    (active : Public (A ++ [b]) A.length) (cap : ActualCap A.length b (Phys.body E r))
    (se : Sealed A (forest (b::(Phys.body E r).cols))) (top : Tops (A.length+1) (Phys.body E r))
    (run : execute A b (Phys.body E r) = some U) (q : ∀ t ∈ U, Check A b t)
    (cost : ∀ t ∈ U, Prices A.length t.new) (next : U.IsChain (Adjacent A b)) :
    Finished A b (Phys.body E r) U ∧ ∀ t ∈ U, Returns A b (Phys.body E r) (log A.length U) t.new := by
  have h := native std st get active cap se top
  have f := complete h run q
  exact ⟨f,native_inverse std st get active cap se top run q cost (physical_chain h.host f next)⟩

end R5Z.HistRun
