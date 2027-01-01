import R5ZFullTermRequests
import R5ZCantorLiftFullRun

namespace R5ZFullTerm
open R5Z.Cantor R5Z.Cantor.Queries R5ZHeadWF
open R5ZTipDepth (enough eval limit more)
open LiftRun (yRun bRun)
open LiftRun.Full (toOrdinary toWeak)
open Weak (Word)
open BTBMS (Forest)
open R5WReselectReview (Cut)
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000

/-- 弱侧在取字母前就检验输入。 -/
def needY (x : Word) := if Weak.valid x then requests Site.ySite yFace x else []
def needB := requests Site.bSite bFace

def bound {X : Type} (k : X → ℕ) (l : List X) := (l.map k).foldl max 0

theorem fits {X : Type} {k : X → ℕ} {l : List X} {x : X} (i : x ∈ l) : k x ≤ bound k l :=
  ((fold_le _ _ _).mp (le_refl (bound k l))).2 (k x) (List.mem_map.mpr ⟨x,i,rfl⟩)

def budgetY (x : Word) := bound depthY (needY x)
def budgetB (y : Forest) := bound depthB (needB y)

def candidate (n : ℕ) := towardY (Heads.letterB (R5ZTipDepth.run bRun yRun BMachine n))

def recheck (y : Forest) := ((candidate (budgetB y) y).map needY).getD []
def budgetBT (y : Forest) := max (budgetB y) (bound depthY (recheck y))

theorem finiteY (x : Word) : ∀ z ∈ needY x, yFace.Fin z := by
  unfold needY
  split
  · next v =>
    obtain ⟨s,rfl⟩ := (Weak.valid_iff _).mp v
    exact requests_fin Site.weak_source words Heads.weak_model s
  simp

theorem finiteB (t : Cut) : ∀ z ∈ needB t.val.val, bFace.Fin z :=
  requests_fin Site.ordinary_source forests Heads.ordinary_model t

/-- 记录扫描覆盖和实际返回，不把头预算耗尽混同于已拒绝。 -/
def Settled {X Z : Type} (A : LiftRun X) (D : LiftRun Z) (P : R5ZTipDepth.Machine X Z)
    (n : ℕ) (l : List X) : Prop := ∀ x ∈ l,
  enough A P n x = true ∧ eval A D P n x = some (limit A D P x)

theorem outerY (x : Word) {n : ℕ} (l : budgetY x ≤ n) :
    Settled yRun bRun YMachine n (needY x) ∧
    toOrdinary n x = Heads.fromY (limit yRun bRun YMachine) x := by
  have s : Settled yRun bRun YMachine n (needY x) := fun z i =>
    ⟨more (enoughY (finiteY x z i)) ((fits i).trans l),evalY (finiteY x z i) ((fits i).trans l)⟩
  refine ⟨s,?_⟩
  change checkY (Heads.letterY (R5ZTipDepth.run yRun bRun YMachine n)) x = checkY _ x
  unfold checkY
  unfold needY at s
  split
  · next v =>
    rw [if_pos v] at s
    exact same_value (A:=Site.ySite) (F:=yFace) (D:=Site.bSite) (G:=bFace) (x:=x)
      (f:=R5ZTipDepth.run yRun bRun YMachine n) (g:=limit yRun bRun YMachine)
      (fun z i => R5ZTipDepth.value (s z i).1) R5ZSupportBT.joinLetters
  rfl

theorem outerB {y : Forest} (v : ∀ z ∈ needB y, bFace.Fin z) {n : ℕ} (l : budgetB y ≤ n) :
    Settled bRun yRun BMachine n (needB y) ∧
    candidate n y = towardY (Heads.letterB (limit bRun yRun BMachine)) y := by
  have s : Settled bRun yRun BMachine n (needB y) := fun z i =>
    ⟨more (enoughB (v z i)) ((fits i).trans l),evalB (v z i) ((fits i).trans l)⟩
  exact ⟨s,same_value (A:=Site.bSite) (F:=bFace) (D:=Site.ySite) (G:=yFace) (x:=y)
    (f:=R5ZTipDepth.run bRun yRun BMachine n) (g:=limit bRun yRun BMachine)
    (fun z i => R5ZTipDepth.value (s z i).1) R5Z.YRestore.restoreY⟩

/-- 候选生成和正向复查共用同一预算，候选失败时没有复查请求。 -/
theorem outerBT {y : Forest} (v : ∀ z ∈ needB y, bFace.Fin z)
    {n : ℕ} (l : budgetBT y ≤ n) :
    Settled bRun yRun BMachine n (needB y) ∧ Settled yRun bRun YMachine n (recheck y) ∧
    toWeak n y = Heads.fromBT (limit yRun bRun YMachine) (limit bRun yRun BMachine) y := by
  obtain ⟨i,j⟩ := max_le_iff.mp l
  obtain ⟨s,r⟩ := outerB v i
  have a := (outerB v le_rfl).2
  refine ⟨s,?_⟩
  change Settled _ _ _ _ _ ∧ ((candidate n y).bind fun x =>
    if toOrdinary n x = some y then some x else none) = _
  unfold Heads.fromBT checkBT
  rw [r,←a]
  unfold recheck at j ⊢
  cases e : candidate (budgetB y) y with
  | none => exact ⟨by intro z h; contradiction,rfl⟩
  | some x =>
    rw [e] at j
    obtain ⟨t,p⟩ := outerY x (n:=n) j
    refine ⟨t,?_⟩
    rw [Option.bind_some,p]
    rfl

theorem outerCut (t : Cut) {n : ℕ} (l : budgetBT t.val.val ≤ n) :
    Settled bRun yRun BMachine n (needB t.val.val) ∧
    Settled yRun bRun YMachine n (recheck t.val.val) ∧
    toWeak n t.val.val = Heads.fromBT (limit yRun bRun YMachine) (limit bRun yRun BMachine) t.val.val :=
  outerBT (finiteB t) l
end R5ZFullTerm
