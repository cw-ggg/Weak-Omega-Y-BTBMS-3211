import R4ValidityGenerated
import BFFinal
import OneYTruth.PairPTO.Epsilon
import Mathlib.SetTheory.Ordinal.Principal

/-! 高端普通森林的实际地址，以及两边使用的序数迭代。 -/
set_option autoImplicit false
namespace R5TriAnchor
open BTBMS

def bare (p : ℕ) : ℕ × Forest := (p, .empty)
def l : Column := [(0, .node [[bare 1, bare 1], [bare 1]])]
def anchor : Forest := .node [[], l]
def r : Column := [bare 0, bare 0]
def jump : Forest := .node [[], l, r]
def ladder (n : ℕ) : Forest := .node [[], l, r, List.replicate (n+1) (bare 2)]
def peak : Forest := .node [[], l, r, [(2, .node [[bare 3]])]]

open TBMSY.BTBMS.NER R4Validity

def start := [2,1,1,1,1,0,1,0]
def extension := [1,1,1,0,2,0,0,1,0,1,1,0,0,0]
def stem := start ++ extension

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
theorem path_anchor : Raw.walk (Raw.limitChild 3) (start ++ [0]) = some (enc anchor) := by
  simp only [anchor,l,bare,enc_node,enc_empty,col,cell,List.map_cons,List.map_nil]
  decide +kernel
theorem path_jump : Raw.walk (Raw.limitChild 3) (stem ++ [0,1]) = some (enc jump) := by
  simp only [jump,r,l,bare,enc_node,enc_empty,col,cell,List.map_cons,List.map_nil]
  decide +kernel
theorem path_peak : Raw.walk (Raw.limitChild 3) (stem ++ [0,2,1,0,1,1,0,1,0,0,0,0,0]) = some (enc peak) := by
  simp only [peak,r,l,bare,enc_node,enc_empty,col,cell,List.map_cons,List.map_nil]
  decide +kernel

theorem peak_step (n : ℕ) : expand peak n = some (ladder n) := by
  have h : tailLayer peak = 1 := by simp [peak, bare, tailLayer, tailLayerCols, tailLayerCol, Tree.empty]
  rw [BTBMS.expand, h]
  change some (expandSpecial n 1 peak) = _
  rw [ladder, List.replicate_succ]
  rfl

theorem paths (n : ℕ) : IsStd anchor ∧ IsStd jump ∧ IsStd peak ∧ IsStd (ladder n) := by
  have s : IsStd peak := (std_iff _).mpr ⟨3, Raw.walk_path path_peak⟩
  exact ⟨(std_iff _).mpr ⟨3, Raw.walk_path path_anchor⟩, (std_iff _).mpr ⟨3, Raw.walk_path path_jump⟩, s, .expand n s (peak_step n)⟩

open Ordinal OneY.PairPTO
open scoped Ordinal

/-- 局部段的嵌入下界与首行挂接上界同时给出基点和不动点。 -/
theorem lifted {a b : Ordinal.{0}} (lo : a ≤ b) (hi : ω ^ b ≤ a) :
    a = b ∧ ω ^ a = a := by
  have t := lo.antisymm ((isNormal_opow one_lt_omega0).strictMono.le_apply.trans hi)
  exact ⟨t, ((isNormal_opow one_lt_omega0).monotone lo |>.trans hi).antisymm
    (isNormal_opow one_lt_omega0).strictMono.le_apply⟩

/-- 每个有限步都严格低于下一 ε 数。 -/
theorem term_lt {a : Ordinal.{0}} (ha : ω ^ a = a) (z : ℕ → Ordinal.{0}) (base : z 0 = a)
    (step : ∀ n, z (n+1) = a * ω ^ z n) (n : ℕ) : z n < epsilonAbove a := by
  have top := epsilonAbove_fixed a
  have closed : IsPrincipal (· + ·) (epsilonAbove a) := top ▸ isPrincipal_add_omega0_opow _
  induction n with
  | zero => rw [base]; exact epsilonAbove_lt _
  | succ n ih =>
    rw [step, ← ha, ← opow_add, ha]
    exact ((isNormal_opow one_lt_omega0).strictMono (closed (epsilonAbove_lt _) ih)).trans_eq top

/-- 若一列从 ε 数出发，逐项执行块挂接，则其上确界是紧接的 ε 数。 -/
theorem jump_limit {a : Ordinal.{0}} (fix : ω ^ a = a) (z : ℕ → Ordinal.{0}) (base : z 0 = a)
    (step : ∀ n, z (n+1) = a * ω ^ z n) : (⨆ n, z n) = epsilonAbove a := by
  have recu (n : ℕ) : z (n+1) = ω ^ (a + z n) := by rw [step, opow_add, fix]
  have hp : 0 < a := (opow_pos a omega0_pos).trans_eq fix
  have norm := isNormal_opow (one_lt_omega0.{0})
  apply le_antisymm
  · exact Ordinal.iSup_le fun n => (term_lt fix z base step n).le
  apply epsilonAbove_le
  · apply Ordinal.lt_iSup_iff.mpr
    refine ⟨1, ?_⟩
    rw [recu 0, base]
    exact (lt_add_of_pos_right a hp).trans_le norm.strictMono.le_apply
  apply le_antisymm _ norm.strictMono.le_apply
  rw [norm.map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le
  intro n
  apply le_trans _ (Ordinal.le_iSup z (n+1))
  rw [recu]
  exact norm.monotone (self_le_add_left _ _)

/-- 挂接在较小 ε 前缀之后，较大的 ε 局部秩保持。 -/
theorem attach_fixed {a b : Ordinal.{0}} (ha : ω ^ a = a) (hb : ω ^ b = b) (lt : a < b) :
    a * ω ^ b = b := by
  have add : a + b = b := (show IsPrincipal (· + ·) b from hb ▸ isPrincipal_add_omega0_opow _).add_eq_right lt
  calc
    a * ω ^ b = ω ^ (a + b) := by rw [opow_add, ha]
    _ = b := by rw [add, hb]

/-- 对局部第 n 项作前缀挂接，指数迭代的下标整体加一。 -/
theorem shifted {a : Ordinal.{0}} (ha : ω ^ a = a) (z : ℕ → Ordinal.{0}) (base : z 0 = a)
    (step : ∀ n, z (n+1) = a * ω ^ z n) :
    (⨆ n, a * ω ^ z n) = a * ω ^ (⨆ n, z n) ∧ a * ω ^ (⨆ n, z n) = epsilonAbove a := by
  have hp : 0 < a := (opow_pos a omega0_pos).trans_eq ha
  constructor
  · rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small,
        (isNormal_mul_right hp).map_iSup bddAbove_of_small]
  · rw [jump_limit ha z base step]
    exact attach_fixed ha (epsilonAbove_fixed _) (epsilonAbove_lt _)

end R5TriAnchor
