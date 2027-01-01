import R5ZFullRealYPut
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5ZFullRealY
open R5Z R5Z.Fee R5Z.Outer R5Z.Failure R5ZStableScanY
open R5ZStableLineY (Key unit leaf base add difference)
open R5ZFullWriteY R5ZFullWriteY.Reduced
open OmegaY.Normalization.Scale Table
variable {i j k n : ℕ} {a : Key}
open R5ZFullReadY (tower tower_succ forestY)
open R5ZYLiftPosition (b)
open R5ZTipStruct (Tree Tip)

/-- 只数 `putStep` 可能递归的单支高链。树大小只用于良基性。 -/
def depth : List YTree → ℕ :=
  WellFounded.fix (measure (sizeOf (α := List YTree))).wf (C := fun _ => ℕ)
    fun ts recur => match ts with
      | [.mk (.odd _ _ hs) _] => recur hs (by
          change sizeOf hs < sizeOf _
          rw [List.cons.sizeOf_spec,Tree.mk.sizeOf_spec,Tip.odd.sizeOf_spec]
          omega) + 1
      | _ => 0

def render (ts : List YTree) := renderBudget (depth ts) ts

def writeY (ts : List YTree) := writeBudget (depth ts) ts

theorem depth_tower (n k i : ℕ) : depth (tower [] ([1] : Y) n k i) = k := by
  induction k generalizing i with
  | zero => rw [depth,WellFounded.fix_eq];rfl
  | succ k ih =>
    rw [tower_succ,depth,WellFounded.fix_eq]
    exact congrArg Nat.succ (ih (i+1))

theorem depth_family (n : ℕ) : depth (forestY n) = n := depth_tower n n 0

theorem rows_all (h : 1 ≤ n) : render (forestY n) = some ((List.range n).map own) := by
  rw [render,render_exact h,depth_family,if_pos le_rfl]

theorem agree_budget (h : 1 ≤ n) (m : ℕ) : writeBudget m (forestY n) =
    if n ≤ m then Reduced.write n (forestY n) else none := by
  have r : Reduced.run n 0 (forestY n) = some ((List.range n).map own) := by
    rw [forestY,R5ZFullWriteY.trace _ _ _ (Nat.zero_add _),List.range_eq_range']
  rw [writeBudget,render_exact h,Reduced.write,r]
  split <;> rfl

theorem agree (h : 1 ≤ n) : writeY (forestY n) = Reduced.write n (forestY n) := by
  rw [writeY,agree_budget h,depth_family,if_pos le_rfl]

theorem old_rows (h : 1 ≤ n) : R5ZFullWriteY.render (forestY n) =
    if n ≤ 320 then some ((List.range n).map own) else none := render_exact h 320

theorem old_write (h : 1 ≤ n) : R5ZFullWriteY.writeY (forestY n) =
    if n ≤ 320 then Reduced.write n (forestY n) else none := agree_budget h 320

theorem agree_iff (h : 2 ≤ n) : R5ZFullWriteY.writeY (forestY n) = Reduced.write n (forestY n) ↔
    n ≤ 320 := by
  obtain ⟨w,e,_⟩ := R5ZFullReadY.family h
  rw [old_write (by omega),write_family (by omega) e]
  split <;> simp_all only [reduceCtorEq]

theorem counterexample : ∃ w, LetterRun.entry (b 321) = [w] ∧
    R5ZFullReadY.read w = some (forestY 321) ∧
    R5ZFullWriteY.render (forestY 321) = none ∧ R5ZFullWriteY.writeY (forestY 321) = none ∧
    Reduced.write 321 (forestY 321) = some w ∧ writeY (forestY 321) = some w := by
  obtain ⟨w,e,_,_,_,_,q⟩ := R5ZFullReadY.family (n:=321) (by omega)
  have r := write_family (by omega) e
  refine ⟨w,e,q,?_,?_,r,(agree (by omega)).trans r⟩
  · rw [old_rows (by omega),if_neg (by omega : ¬321 ≤ 320)]
  rw [old_write (by omega),if_neg (by omega : ¬321 ≤ 320)]

open R5Z.StrongRun R5Z.LetterRun OmegaY.Normalization.Scale.Machine
open OmegaY.Expansion.Dynamics (Expr)
open R5ZZoneYRun

theorem actual_table {w : Y} (h : 1 ≤ n) (v : LetterRun.entry (b n) = [w]) :
    ∃ t : Expr, t.val = fullHead w ∧
      (render (forestY n)).bind fill = some (rows (quickInput t)) ∧
      decode (rows (quickInput t)) = fullHead w := by
  obtain ⟨t,e,a,l,c⟩ := R5ZFullReadY.chain h v
  have r := quickInput_ok t
  have b' : R5ZFullWriteY.front (quickInput t) (n+3) = rows (quickInput t) := by
    rw [R5ZFullWriteY.front,rows,r.len,code_n,l]
  refine ⟨t,e,?_,(decode_rows r).trans e⟩
  rw [rows_all h,Option.bind_some,built r a c le_rfl,b']
end R5ZFullRealY
