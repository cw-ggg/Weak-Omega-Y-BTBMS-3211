import R5ZTermOuterCoverage
import R5ZPasteDecide

namespace R5ZTermOuter
open R5Z.Cantor.Queries R5ZTipDepth
open R5Z.Cantor.Weak (Word)
open BTBMS (Forest)
open R5ZOuterFuel.Native (runY runBT approxY approxBT)
set_option maxHeartbeats 2200000

variable {p : Port Word} {q : Port Forest} {x : Word} {y : Forest} {n : ℕ}

private theorem reject {X Z : Type} {u : X} {f : X → Option Z} {g : ℕ → X → Option Z}
    (a : R5ZOuterFuel.Approximates g f) : f u = none ↔ ∀ m, g m u = none := by
  simp only [Option.eq_none_iff_forall_not_mem,Option.mem_def]
  exact ⟨fun h m z e => h z ((a.graph u z).mpr ⟨m,e⟩),fun h z e => by
    obtain ⟨m,k⟩ := (a.graph u z).mp e
    exact h m z k⟩

/-- 这四个逐输入定理只用可计算的覆盖检查，无须端口的全局预算。 -/
theorem readyY_graph (h : readyY p q n x = true) : runY p q n x = some y ↔
    ∃ m, runY p q m x = some y := by
  rw [word_eq h]
  exact (approxY p q).graph x y

theorem readyBT_graph (h : readyBT p q n y = true) : runBT p q n y = some x ↔
    ∃ m, runBT p q m y = some x := by
  rw [reverse_eq h]
  exact (approxBT p q).graph y x

theorem readyY_reject (h : readyY p q n x = true) : runY p q n x = none ↔
    ∀ m, runY p q m x = none := by
  rw [word_eq h]
  exact reject (approxY p q)

theorem readyBT_reject (h : readyBT p q n y = true) : runBT p q n y = none ↔
    ∀ m, runBT p q m y = none := by
  rw [reverse_eq h]
  exact reject (approxBT p q)

variable (d : Budget p q)

def decideY (x : Word) := runY p q (budgetY d x) x

def rawBudget (y : Forest) := if R5ZPaste.check y then budgetBT d y else 0

def decideBT (y : Forest) := if R5ZPaste.check y then runBT p q (budgetBT d y) y else none

theorem decideY_eq (x : Word) : decideY d x = finalY p q x := (outerY d x le_rfl).2

theorem decideBT_eq (v : R5ZSupportBT.Native y) : decideBT d y = finalBT p q y := by
  rw [decideBT,if_pos (R5ZPaste.check_iff.mpr v)]
  exact (outerBT d (native_ready d v) le_rfl).2.2

theorem decideY_graph : decideY d x = some y ↔ ∃ m, runY p q m x = some y :=
  readyY_graph (enoughWord d x le_rfl)

theorem decideY_reject : decideY d x = none ↔ ∀ m, runY p q m x = none :=
  readyY_reject (enoughWord d x le_rfl)

theorem decideBT_graph : decideBT d y = some x ↔
    R5ZSupportBT.Native y ∧ ∃ m, runBT p q m y = some x := by
  by_cases v : R5ZSupportBT.Native y
  · rw [decideBT_eq d v,and_iff_right v]
    exact (approxBT p q).graph y x
  simp [decideBT,mt R5ZPaste.check_iff.mp v,v]

theorem decideBT_reject : decideBT d y = none ↔
    ¬ R5ZSupportBT.Native y ∨ ∀ m, runBT p q m y = none := by
  by_cases v : R5ZSupportBT.Native y
  · rw [decideBT_eq d v,or_iff_right (not_not.mpr v)]
    exact reject (approxBT p q)
  simp [decideBT,mt R5ZPaste.check_iff.mp v,v]

theorem cut_graph (t : R5WReselectReview.Cut) : decideBT d t.val.val = some x ↔
    ∃ m, runBT p q m t.val.val = some x := by
  rw [decideBT_graph d,and_iff_right (show R5ZSupportBT.Native t.val.val from ⟨t,rfl⟩)]

theorem cut_reject (t : R5WReselectReview.Cut) : decideBT d t.val.val = none ↔
    ∀ m, runBT p q m t.val.val = none := by
  rw [decideBT_eq d ⟨t,rfl⟩]
  exact reject (approxBT p q)

/-- 可以只生成一次候选，再对候选独立地取自动正向预算。 -/
theorem recheck_iff (v : R5ZSupportBT.Native y) : decideBT d y = some x ↔
    candidate p q (budgetB d y) y = some x ∧ decideY d x = some y := by
  rw [decideBT_eq d v,candidate_eq (native_ready d v),decideY_eq]
  exact checked

theorem rechecked (e : decideBT d y = some x) : decideY d x = some y :=
  ((recheck_iff d ((decideBT_graph d).mp e).1).mp e).2

theorem valid (e : decideY d x = some y) : R5Z.Cantor.Weak.valid x := by
  rw [decideY_eq,finalY,Heads.fromY,checkY] at e
  split at e
  · assumption
  contradiction

theorem outside (h : ¬ R5ZSupportBT.Native y) : rawBudget d y = 0 ∧ decideBT d y = none := by
  simp [rawBudget,decideBT,mt R5ZPaste.check_iff.mp h]

/-- 指定预算下，外层 none 表示覆盖尚未确立，内层 none 表示确定拒绝。 -/
def probeY (p : Port Word) (q : Port Forest) (n : ℕ) (x : Word) :=
  if readyY p q n x then some (runY p q n x) else none

def checkedBT (p : Port Word) (q : Port Forest) (n : ℕ) (y : Forest) :=
  if R5ZPaste.check y then
    if readyBT p q n y then some (runBT p q n y) else none
  else some none

theorem probeY_short : probeY p q n x = none ↔ readyY p q n x = false := by simp [probeY]

theorem checkedBT_short : checkedBT p q n y = none ↔
    R5ZSupportBT.Native y ∧ readyBT p q n y = false := by
  unfold checkedBT
  rw [←R5ZPaste.check_iff]
  split <;> simp_all

theorem probeY_reject : probeY p q n x = some none ↔
    readyY p q n x = true ∧ ∀ m, runY p q m x = none := by
  unfold probeY
  split
  · next h => rw [Option.some.injEq,and_iff_right h,readyY_reject h]
  next h => simp [h]

theorem checkedBT_reject : checkedBT p q n y = some none ↔ ¬ R5ZSupportBT.Native y ∨
    (readyBT p q n y = true ∧ ∀ m, runBT p q m y = none) := by
  unfold checkedBT
  rw [←R5ZPaste.check_iff]
  split
  · next v =>
    rw [or_iff_right (not_not.mpr v)]
    split
    · next h => rw [Option.some.injEq,and_iff_right h,readyBT_reject h]
    next h => simp [h]
  next v => simp [v]

theorem word_done (l : budgetY d x ≤ n) : probeY p q n x = some (decideY d x) := by
  rw [probeY,if_pos (enoughWord d x l),(outerY d x l).2,decideY_eq]

theorem raw_done (l : rawBudget d y ≤ n) : checkedBT p q n y = some (decideBT d y) := by
  unfold checkedBT
  unfold rawBudget at l
  split
  · next h =>
    rw [if_pos h] at l
    have v := R5ZPaste.check_iff.mp h
    have k := (passes d (native_ready d v) l).1
    rw [if_pos k,reverse_eq k,decideBT_eq d v]
  next h => rw [(outside d (mt R5ZPaste.check_iff.mpr h)).2]

/-- 预算函数的不同选择不影响任一原始输入的结果。 -/
theorem independent (e : Budget p q) : decideY d = decideY e ∧ decideBT d = decideBT e := by
  constructor
  · funext w
    rw [decideY_eq,decideY_eq]
  funext z
  apply Option.ext
  intro w
  rw [decideBT_graph,decideBT_graph]
end R5ZTermOuter
