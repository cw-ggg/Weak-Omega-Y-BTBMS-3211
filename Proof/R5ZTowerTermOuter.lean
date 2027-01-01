import R5ZTowerTermBudget

namespace R5ZTowerTerm
open R5Z.Cantor R5Z.Cantor.Queries R5ZHeadWF
open R5ZTipDepth (enough eval limit more)
open LiftRun (yRun bRun)
open LiftRun.Tower (toOrdinary toWeak)
open Weak (Word)
open BTBMS (Forest)
open R5WReselectReview (Cut)
open R5ZFullTerm (needY needB budgetY budgetB depthY depthB bound fits Settled same_value)
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000

noncomputable def finalY := Heads.fromY (limit yRun bRun YMachine)
noncomputable def finalB := towardY (Heads.letterB (limit bRun yRun BMachine))
noncomputable def finalBT := Heads.fromBT (limit yRun bRun YMachine) (limit bRun yRun BMachine)

def candidate (n : ℕ) := towardY (Heads.letterB (R5ZTipDepth.run bRun yRun BMachine n))
def again (n : ℕ) (y : Forest) := ((candidate n y).map needY).getD []
def recheck (y : Forest) := again (budgetB y) y
def budgetBT (y : Forest) := max (budgetB y) (bound depthY (recheck y))

def readyY (n : ℕ) (x : Word) := (needY x).all (enough yRun YMachine n)
def readyB (n : ℕ) (y : Forest) := (needB y).all (enough bRun BMachine n)
def readyBT (n : ℕ) (y : Forest) := readyB n y && (again n y).all (enough yRun YMachine n)

variable {x : Word} {y : Forest} {n : ℕ}

theorem settle {X Z : Type} {A : LiftRun X} {D : LiftRun Z} {P : R5ZTipDepth.Machine X Z}
    {l : List X} (h : l.all (enough A P n) = true) : Settled A D P n l := by
  intro z i
  have u := List.all_eq_true.mp h z i
  exact ⟨u,covered u⟩

theorem enoughWord (x : Word) (l : budgetY x ≤ n) : readyY n x = true :=
  List.all_eq_true.mpr fun z i => more (enoughY (R5ZFullTerm.finiteY x z i).1) ((fits i).trans l)

theorem enoughCandidate (v : ∀ z ∈ needB y, bFace.real z) (l : budgetB y ≤ n) : readyB n y = true :=
  List.all_eq_true.mpr fun z i => more (enoughB (v z i)) ((fits i).trans l)

theorem word_eq (h : readyY n x = true) : toOrdinary n x = finalY x := by
  change checkY (Heads.letterY (R5ZTipDepth.run yRun bRun YMachine n)) x = checkY _ x
  unfold checkY
  unfold readyY needY at h
  split
  · next v =>
    rw [if_pos v] at h
    exact same_value (A:=Site.ySite) (F:=yFace) (D:=Site.bSite) (G:=bFace) (x:=x)
      (f:=R5ZTipDepth.run yRun bRun YMachine n) (g:=limit yRun bRun YMachine)
      (fun z i => R5ZTipDepth.value (List.all_eq_true.mp h z i)) R5ZSupportBT.joinLetters
  rfl

theorem candidate_eq (h : readyB n y = true) : candidate n y = finalB y :=
  same_value (A:=Site.bSite) (F:=bFace) (D:=Site.ySite) (G:=yFace) (x:=y)
    (f:=R5ZTipDepth.run bRun yRun BMachine n) (g:=limit bRun yRun BMachine)
    (fun z i => R5ZTipDepth.value (List.all_eq_true.mp h z i)) R5Z.YRestore.restoreY

theorem reverse_eq (h : readyBT n y = true) : toWeak n y = finalBT y := by
  rw [readyBT,Bool.and_eq_true] at h
  obtain ⟨i,j⟩ := h
  change ((candidate n y).bind fun x => if toOrdinary n x = some y then some x else none) =
    ((finalB y).bind fun x => if finalY x = some y then some x else none)
  rw [←candidate_eq i]
  unfold again at j
  cases e : candidate n y with
  | none => rfl
  | some x =>
    rw [e] at j
    rw [Option.bind_some,Option.bind_some,word_eq (x:=x) (n:=n) j]

theorem outerY (x : Word) (l : budgetY x ≤ n) :
    Settled yRun bRun YMachine n (needY x) ∧ toOrdinary n x = finalY x :=
  ⟨settle (enoughWord x l),word_eq (enoughWord x l)⟩

theorem outerB (h : readyB n y = true) :
    Settled bRun yRun BMachine n (needB y) ∧ candidate n y = finalB y :=
  ⟨settle h,candidate_eq h⟩

/-- 原始输入也可直接给出候选表的布尔覆盖证书，不必出示实头证明。 -/
theorem passes (h : readyB (budgetB y) y = true) (l : budgetBT y ≤ n) :
    readyBT n y = true ∧ again n y = recheck y := by
  obtain ⟨i,j⟩ := max_le_iff.mp l
  have k : readyB n y = true := List.all_eq_true.mpr fun z m => more (List.all_eq_true.mp h z m) i
  have e : again n y = recheck y := by unfold recheck again; rw [candidate_eq k,candidate_eq h]
  refine ⟨?_,e⟩
  rw [readyBT,Bool.and_eq_true,e]
  refine ⟨k,?_⟩
  unfold recheck again at j ⊢
  cases r : candidate (budgetB y) y with
  | none => rfl
  | some x => rw [r] at j; exact enoughWord x j

theorem outerBT (h : readyB (budgetB y) y = true) (l : budgetBT y ≤ n) :
    Settled bRun yRun BMachine n (needB y) ∧ Settled yRun bRun YMachine n (recheck y) ∧
    toWeak n y = finalBT y := by
  obtain ⟨t,e⟩ := passes h l
  refine ⟨?_,?_,reverse_eq t⟩
  · rw [readyBT,Bool.and_eq_true] at t; exact settle t.1
  rw [readyBT,Bool.and_eq_true,e] at t; exact settle t.2

theorem native_ready (v : R5ZSupportBT.Native y) : readyB (budgetB y) y = true := by
  obtain ⟨t,rfl⟩ := v
  exact enoughCandidate (fun z i => (R5ZFullTerm.finiteB t z i).1) le_rfl

theorem outerCut (t : Cut) (l : budgetBT t.val.val ≤ n) :
    Settled bRun yRun BMachine n (needB t.val.val) ∧ Settled yRun bRun YMachine n (recheck t.val.val) ∧
    toWeak n t.val.val = finalBT t.val.val := outerBT (native_ready ⟨t,rfl⟩) l
end R5ZTowerTerm
