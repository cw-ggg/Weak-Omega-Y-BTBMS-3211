import R5ZTowerTermOuter
import R5ZOuterFuel

namespace R5ZTermOuter
open R5Z.Cantor R5Z.Cantor.Queries R5ZHeadWF
open R5ZTipDepth (Port forward backward enough limit more)
open LiftRun (yRun bRun)
open Weak (Word)
open BTBMS (Forest)
open R5ZFullTerm (needY needB bound fits Settled same_value)
open R5ZOuterFuel.Native (runY runBT)
open R5ZTowerTerm (settle)
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000

/-- 只在压紧后的有限头上要求单头预算。 -/
structure Budget (p : Port Word) (q : Port Forest) where
  depthY : Word → ℕ
  depthB : Forest → ℕ
  enoughY : ∀ {z}, yFace.Fin z → enough yRun (forward p q) (depthY z) z = true
  enoughB : ∀ {z}, bFace.Fin z → enough bRun (backward q p) (depthB z) z = true

variable (p : Port Word) (q : Port Forest)

noncomputable def finalY := Heads.fromY (limit yRun bRun (forward p q))
noncomputable def finalB := towardY (Heads.letterB (limit bRun yRun (backward q p)))
noncomputable def finalBT := Heads.fromBT (limit yRun bRun (forward p q)) (limit bRun yRun (backward q p))

/-- 第一遍沿普通侧生成候选。若失败，第二遍没有请求。 -/
def candidate (n : ℕ) := towardY (Heads.letterB (R5ZTipDepth.run bRun yRun (backward q p) n))
def again (n : ℕ) (y : Forest) := ((candidate p q n y).map needY).getD []

def readyY (n : ℕ) (x : Word) := (needY x).all (enough yRun (forward p q) n)
def readyB (n : ℕ) (y : Forest) := (needB y).all (enough bRun (backward q p) n)
def readyBT (n : ℕ) (y : Forest) := readyB p q n y && (again p q n y).all (enough yRun (forward p q) n)

variable {p q} {x : Word} {y : Forest} {n : ℕ}

/-- 复查表的有限性不依赖端口正确性或候选合法性。 -/
theorem finiteAgain (p : Port Word) (q : Port Forest) (n : ℕ) (y : Forest) :
    ∀ z ∈ again p q n y, yFace.Fin z := by
  unfold again
  cases candidate p q n y with
  | none => intro z i; contradiction
  | some x => exact R5ZFullTerm.finiteY x

theorem finiteNative (v : R5ZSupportBT.Native y) : ∀ z ∈ needB y, bFace.Fin z := by
  obtain ⟨t,rfl⟩ := v
  exact R5ZFullTerm.finiteB t

theorem word_eq (h : readyY p q n x = true) : runY p q n x = finalY p q x := by
  change checkY (Heads.letterY (R5ZTipDepth.run yRun bRun (forward p q) n)) x = checkY _ x
  unfold checkY
  unfold readyY needY at h
  split
  · next v =>
    rw [if_pos v] at h
    exact same_value (A:=Site.ySite) (F:=yFace) (D:=Site.bSite) (G:=bFace) (x:=x)
      (f:=R5ZTipDepth.run yRun bRun (forward p q) n) (g:=limit yRun bRun (forward p q))
      (fun z i => R5ZTipDepth.value (List.all_eq_true.mp h z i)) R5ZSupportBT.joinLetters
  rfl

theorem candidate_eq (h : readyB p q n y = true) : candidate p q n y = finalB p q y :=
  same_value (A:=Site.bSite) (F:=bFace) (D:=Site.ySite) (G:=yFace) (x:=y)
    (f:=R5ZTipDepth.run bRun yRun (backward q p) n) (g:=limit bRun yRun (backward q p))
    (fun z i => R5ZTipDepth.value (List.all_eq_true.mp h z i)) R5Z.YRestore.restoreY

theorem reverse_eq (h : readyBT p q n y = true) : runBT p q n y = finalBT p q y := by
  rw [readyBT,Bool.and_eq_true] at h
  obtain ⟨i,j⟩ := h
  apply Option.ext
  intro x
  unfold runBT finalBT Heads.fromBT
  rw [checked,checked]
  change candidate p q n y = some x ∧ runY p q n x = some y ↔
    finalB p q y = some x ∧ finalY p q x = some y
  rw [←candidate_eq i]
  refine and_congr_right fun e => ?_
  unfold again at j
  rw [e] at j
  rw [word_eq (p:=p) (q:=q) (x:=x) (n:=n) j]

variable (d : Budget p q)

def budgetY (x : Word) := bound d.depthY (needY x)
def budgetB (y : Forest) := bound d.depthB (needB y)
def recheck (y : Forest) := again p q (budgetB d y) y
def budgetBT (y : Forest) := max (budgetB d y) (bound d.depthY (recheck d y))

theorem enoughWord (x : Word) (l : budgetY d x ≤ n) : readyY p q n x = true :=
  List.all_eq_true.mpr fun z i => more (d.enoughY (R5ZFullTerm.finiteY x z i)) ((fits i).trans l)

theorem enoughCandidate (v : ∀ z ∈ needB y, bFace.Fin z) (l : budgetB d y ≤ n) :
    readyB p q n y = true :=
  List.all_eq_true.mpr fun z i => more (d.enoughB (v z i)) ((fits i).trans l)

theorem native_ready (v : R5ZSupportBT.Native y) : readyB p q (budgetB d y) y = true :=
  enoughCandidate d (finiteNative v) le_rfl

theorem outerY (x : Word) (l : budgetY d x ≤ n) :
    Settled yRun bRun (forward p q) n (needY x) ∧ runY p q n x = finalY p q x :=
  ⟨settle (enoughWord d x l),word_eq (enoughWord d x l)⟩

/-- 任意原始森林，只要第一遍确已覆盖，就能在加大预算后复用同一张复查表。 -/
theorem passes (h : readyB p q (budgetB d y) y = true) (l : budgetBT d y ≤ n) :
    readyBT p q n y = true ∧ again p q n y = recheck d y := by
  obtain ⟨i,j⟩ := max_le_iff.mp l
  have k : readyB p q n y = true := List.all_eq_true.mpr fun z m => more (List.all_eq_true.mp h z m) i
  have e : again p q n y = recheck d y := by unfold recheck again; rw [candidate_eq k,candidate_eq h]
  refine ⟨?_,e⟩
  rw [readyBT,Bool.and_eq_true,e]
  exact ⟨k,List.all_eq_true.mpr fun z m =>
    more (d.enoughY (finiteAgain p q (budgetB d y) y z m)) ((fits m).trans j)⟩

theorem outerBT (h : readyB p q (budgetB d y) y = true) (l : budgetBT d y ≤ n) :
    Settled bRun yRun (backward q p) n (needB y) ∧ Settled yRun bRun (forward p q) n (recheck d y) ∧
    runBT p q n y = finalBT p q y := by
  obtain ⟨t,e⟩ := passes d h l
  refine ⟨?_,?_,reverse_eq t⟩
  · rw [readyBT,Bool.and_eq_true] at t; exact settle t.1
  rw [readyBT,Bool.and_eq_true,e] at t; exact settle t.2

theorem outerCut (t : R5WReselectReview.Cut) (l : budgetBT d t.val.val ≤ n) :
    Settled bRun yRun (backward q p) n (needB t.val.val) ∧
    Settled yRun bRun (forward p q) n (recheck d t.val.val) ∧
    runBT p q n t.val.val = finalBT p q t.val.val := outerBT d (native_ready d ⟨t,rfl⟩) l
end R5ZTermOuter
