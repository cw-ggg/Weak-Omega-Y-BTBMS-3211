import R5ZCantorLiftEvenBudget
import R5ZEvenFamilyRun
/-! The weak reader verifies every following even row. The bound is independent
of the number of siblings. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 21000
namespace R5Z.Cantor.Queries.LiftRun.Even
open R5ZEvenBT (table weakTrees trees)
open R5ZEvenFamily (readMany)
open R5ZSelfTerm (unread)
open R5ZRenameBT (least)
open R5ZTipStruct (Ext)
open R5ZTipDepth (inner)

abbrev toBT := toOrdinary readMany
abbrev toY := toWeak readMany
abbrev weakMachine := send readMany
abbrev ordinaryMachine := back readMany

theorem all (k : ℕ) : Row readMany k := by
  refine ⟨R5ZEvenFamily.single k,?_⟩
  match k with
  | 0 => exact getY readMany false
  | 1 => exact getY readMany true
  | n+2 =>
    have a : Self.yPort.read (letter (n+2)) = none := R5ZEvenFamily.self_reject n
    have b : readMany (letter (n+2)) = some (weakTrees (n+2)) := R5ZEvenFamily.run _
    simp only [yPort,a,b];rfl

theorem requests (k : ℕ) :
    inner weakMachine (letter k) = List.replicate k [4] ∧
    inner ordinaryMachine (R5ZEvenBT.head k) = List.replicate k least :=
  ((all k).heads 0).2.2

theorem exact (k m : ℕ) :
    toBT m (input k) = (if cost k ≤ m then some (table k) else none) ∧
    toY m (table k) = (if cost k ≤ m then some (input k) else none) := (all k).exact m

theorem both (k n : ℕ) :
    toBT (n+2) (input k) = some (table k) ∧ toY (n+2) (table k) = some (input k) := (all k).both n

theorem ordered {k j : ℕ} : input k < input j ↔ table k < table j :=
  strict.lt_iff_lt.trans R5ZEvenBT.table_strict.lt_iff_lt.symm

theorem oldB_missing (k m : ℕ) : Self.toWeak m (table k) = none :=
  missingB (R5ZTipDepth.run yRun bRun R5ZSelfTerm.YMachine m)
    (j:=R5ZTipDepth.run bRun yRun R5ZSelfTerm.BMachine m)
    (unread (P:=R5ZSelfTerm.BMachine) (target k).stable (skip_read k) m)

theorem oldY_missing (k m : ℕ) : Self.toOrdinary m (input k) = none := by
  apply missingY (g:=R5ZTipDepth.run yRun bRun R5ZSelfTerm.YMachine m) (all k).native
  match k with
  | 0 => exact (R5ZSelfTerm.eval_reject.mp R5ZSelfTerm.Checks.eight).2 m
  | 1 => exact (R5ZSelfTerm.eval_reject.mp R5ZSelfTerm.Checks.rejected).2 m
  | n+2 =>
    exact unread (A:=yRun) (D:=bRun) (x:=letter (n+2)) (P:=R5ZSelfTerm.YMachine) (all (n+2)).native.stable
      (R5ZEvenFamily.self_reject n) m

theorem extension (n : ℕ) : Ext (Self.toOrdinary n) (toBT n) ∧ Ext (Self.toWeak n) (toY n) ∧
    ∀ k, toBT (n+2) (input k) = some (table k) ∧ toY (n+2) (table k) = some (input k) ∧
      ∀ m, Self.toOrdinary m (input k) = none ∧ Self.toWeak m (table k) = none :=
  ⟨(retains readMany n).1,(retains readMany n).2,fun k =>
    ⟨(both k n).1,(both k n).2,fun m => ⟨oldY_missing k m,oldB_missing k m⟩⟩⟩
end R5Z.Cantor.Queries.LiftRun.Even
