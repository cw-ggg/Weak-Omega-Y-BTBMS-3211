import R5ZEvenTermOuter

namespace R5ZEvenTerm
open R5Z.Cantor.Queries R5ZHeadWF R5ZTipDepth
open LiftRun (yRun bRun)
open LiftRun.Even (weakMachine ordinaryMachine yPort bPort toBT)
open R5Z.Cantor.Weak (Word)
open BTBMS (Forest)
open R5ZOuterFuel.Native (approxY approxBT)
set_option maxHeartbeats 2300000

variable {x : Word} {y : Forest} {n : ℕ}

def probeY (n : ℕ) (x : Word) := if readyY n x then some (toBT n x) else none
def probeBT (n : ℕ) (y : Forest) := if readyBT n y then some (LiftRun.Even.toY n y) else none

theorem probeY_eq (n : ℕ) (x : Word) : probeY n x = if readyY n x then some (finalY x) else none := by
  unfold probeY; split
  · next h => rw [word_eq h]
  rfl

theorem probeBT_eq (n : ℕ) (y : Forest) : probeBT n y = if readyBT n y then some (finalBT y) else none := by
  unfold probeBT; split
  · next h => rw [reverse_eq h]
  rfl

private theorem no_success {X Z : Type} {u : X} {f : X → Option Z} {g : ℕ → X → Option Z}
    (a : R5ZOuterFuel.Approximates g f) : f u = none ↔ ∀ m, g m u = none := by
  simp only [Option.eq_none_iff_forall_not_mem,Option.mem_def]
  exact ⟨fun h m z e => h z ((a.graph u z).mpr ⟨m,e⟩),fun h z e => by
    obtain ⟨m,k⟩ := (a.graph u z).mp e
    exact h m z k⟩

theorem probeY_reject : probeY n x = some none ↔ readyY n x = true ∧ ∀ m, toBT m x = none := by
  have g : finalY x = none ↔ ∀ m, toBT m x = none := no_success (approxY (yPort R5ZEvenFamily.readMany) bPort)
  rw [probeY_eq,←g]; split <;> simp_all

theorem probeBT_reject : probeBT n y = some none ↔ readyBT n y = true ∧ ∀ m, LiftRun.Even.toY m y = none := by
  have g : finalBT y = none ↔ ∀ m, LiftRun.Even.toY m y = none := no_success (approxBT (yPort R5ZEvenFamily.readMany) bPort)
  rw [probeBT_eq,←g]; split <;> simp_all

/-- 原始普通输入先验 Cut。域外无需对未检查的递归调用作任何假设。 -/
def rawBudget (y : Forest) := if R5ZPaste.check y then budgetBT y else 0
def checkedBT (n : ℕ) (y : Forest) := if R5ZPaste.check y then probeBT n y else some none

def decideY (x : Word) := toBT (budgetY x) x
def decideBT (y : Forest) := if R5ZPaste.check y then LiftRun.Even.toY (budgetBT y) y else none

theorem word_done (l : budgetY x ≤ n) : probeY n x = some (decideY x) := by
  rw [probeY_eq,if_pos (enoughWord x l),decideY,(outerY x le_rfl).2]

theorem raw_done (l : rawBudget y ≤ n) : checkedBT n y = some (decideBT y) := by
  unfold checkedBT decideBT
  unfold rawBudget at l
  split
  · next h =>
    rw [if_pos h] at l
    have v := native_ready (R5ZPaste.check_iff.mp h)
    rw [probeBT_eq,if_pos (passes v l).1,(outerBT v le_rfl).2.2]
  rfl

theorem decideY_graph : decideY x = some y ↔ ∃ m, toBT m x = some y := by
  rw [decideY,(outerY x le_rfl).2]
  exact (approxY (yPort R5ZEvenFamily.readMany) bPort).graph x y

theorem decideBT_graph : decideBT y = some x ↔ R5ZSupportBT.Native y ∧ ∃ m, LiftRun.Even.toY m y = some x := by
  unfold decideBT
  split
  · next h =>
    have v := R5ZPaste.check_iff.mp h
    rw [(outerBT (native_ready v) le_rfl).2.2,and_iff_right v]
    exact (approxBT (yPort R5ZEvenFamily.readMany) bPort).graph y x
  next h => simp [mt R5ZPaste.check_iff.mpr h]

theorem decideBT_reject : decideBT y = none ↔
    ¬ R5ZSupportBT.Native y ∨ ∀ m, LiftRun.Even.toY m y = none := by
  by_cases v : R5ZSupportBT.Native y
  · rw [decideBT,if_pos (R5ZPaste.check_iff.mpr v),(outerBT (native_ready v) le_rfl).2.2,
      or_iff_right (not_not.mpr v)]
    exact no_success (approxBT (yPort R5ZEvenFamily.readMany) bPort)
  simp [decideBT,mt R5ZPaste.check_iff.mp v,v]

theorem outside (h : R5ZPaste.check y = false) : rawBudget y = 0 ∧ decideBT y = none ∧
    ∀ w, ¬ R5Translator.EqualRank w y := by
  refine ⟨by simp [rawBudget,h],by simp [decideBT,h],?_⟩
  rintro _ ⟨_,t,_,rfl,_⟩
  exact Bool.false_ne_true (h.symm.trans (R5ZPaste.check_iff.mpr ⟨t,rfl⟩))

theorem rechecked (e : decideBT y = some x) : decideY x = some y := by
  obtain ⟨_,m,h⟩ := decideBT_graph.mp e
  exact decideY_graph.mpr ⟨m,(checked.mp h).2⟩

theorem probeY_short : probeY n x = none ↔ readyY n x = false := by simp [probeY]

theorem probeBT_short : probeBT n y = none ↔ readyBT n y = false := by simp [probeBT]

theorem decideY_eq (x : Word) : decideY x = finalY x := (outerY x le_rfl).2

theorem decideBT_eq (v : R5ZSupportBT.Native y) : decideBT y = finalBT y := by
  rw [decideBT,if_pos (R5ZPaste.check_iff.mpr v)]
  exact (outerBT (native_ready v) le_rfl).2.2

theorem decideY_reject : decideY x = none ↔ ∀ m, toBT m x = none := by
  rw [decideY_eq]
  exact no_success (approxY (yPort R5ZEvenFamily.readMany) bPort)

theorem checkedBT_short : checkedBT n y = none ↔ R5ZSupportBT.Native y ∧ readyBT n y = false := by
  unfold checkedBT
  rw [←R5ZPaste.check_iff]
  split <;> simp_all [probeBT_short]

theorem checkedBT_reject : checkedBT n y = some none ↔
    ¬ R5ZSupportBT.Native y ∨ (readyBT n y = true ∧ ∀ m, LiftRun.Even.toY m y = none) := by
  unfold checkedBT
  rw [←R5ZPaste.check_iff]
  split <;> simp_all [probeBT_reject]

/-- 已验域的反查等价于按首遍预算读出候选，再对该词独立作自动正查。 -/
theorem recheck_iff (v : R5ZSupportBT.Native y) : decideBT y = some x ↔
    candidate (budgetB y) y = some x ∧ decideY x = some y := by
  rw [decideBT_eq v,candidate_eq (native_ready v),decideY_eq]
  exact checked

theorem valid (e : decideY x = some y) : R5Z.Cantor.Weak.valid x := by
  rw [decideY_eq,finalY,Heads.fromY,checkY] at e
  split at e
  · assumption
  contradiction

open R5WReselectReview (point)

theorem native_std (t : BTBMS.Std) : R5ZSupportBT.Native t.val ↔ BTBMS.Std.lt t point := by
  constructor
  · rintro ⟨u,e⟩
    have r : t = u.val := Subtype.ext e
    rw [r]; exact u.property
  exact fun h => ⟨⟨t,h⟩,rfl⟩

theorem std_graph (t : BTBMS.Std) : decideBT t.val = some x ↔
    BTBMS.Std.lt t point ∧ ∃ m, LiftRun.Even.toY m t.val = some x := by
  rw [decideBT_graph,native_std]

theorem std_reject (t : BTBMS.Std) : decideBT t.val = none ↔
    ¬ BTBMS.Std.lt t point ∨ ∀ m, LiftRun.Even.toY m t.val = none := by
  rw [decideBT_reject,native_std]
end R5ZEvenTerm
