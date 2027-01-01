import R5ZCantorLiftAutomatic
import R5ZCantorLiftDeepRank
/-! The two recursive families at their native inputs, using the automatic
budget inferred from the actual calls, including the reverse check. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 23000
namespace R5Z.Cantor.Queries.LiftRun.Deep
open R5Translator (EqualRank)
open R5ZTipStruct (Ext)
open Weak (Word)
open BTBMS (Forest)
open R5ZEvenBody (table)

abbrev decideY := Automatic.toOrdinary yRead bRead
abbrev decideBT := Automatic.toWeak yRead bRead

theorem keep : Ext R5ZEvenTerm.decideY decideY ∧ Ext R5ZEvenTerm.decideBT decideBT := by
  constructor
  · intro x y h
    obtain ⟨n,e⟩ := R5ZEvenTerm.decideY_graph.mp h
    exact (Automatic.acceptY yRead bRead).mpr ⟨n,(retains n).1 _ _ e⟩
  intro y x h
  obtain ⟨t,n,e⟩ := R5ZEvenTerm.decideBT_graph.mp h
  exact (Automatic.acceptB yRead bRead).mpr ⟨t,n,(retains n).2 _ _ e⟩

theorem family (k : ℕ) : decideY (input k) = some (table k) ∧ decideBT (table k) = some (input k) ∧
    R5ZEvenTerm.decideY (input k) = none ∧ R5ZEvenTerm.decideBT (table k) = none :=
  ⟨(Automatic.acceptY yRead bRead).mpr ⟨3,(both k 0).1⟩,
    (Automatic.acceptB yRead bRead).mpr ⟨R5ZEvenBody.native k,3,(both k 0).2⟩,
    R5ZEvenTerm.decideY_reject.mpr (R5ZNestPrior.missed k),R5ZEvenTerm.decideBT_reject.mpr (.inr (missed k))⟩

theorem automatic (k : ℕ) (x : Word) (y : Forest) :
    (decideY (input k) = some y ↔ EqualRank (input k) y) ∧
    (decideBT (table k) = some x ↔ EqualRank x (table k)) := by
  rw [(family k).1,(family k).2.1,Option.some.injEq,Option.some.injEq]
  exact Even.unique (rank k) x y

theorem previous (k : ℕ) (x : Word) (y : Forest) :
    (decideY (Even.input k) = some y ↔ EqualRank (Even.input k) y) ∧
    (decideBT (R5ZEvenBT.table k) = some x ↔ EqualRank x (R5ZEvenBT.table k)) := by
  rw [keep.1 _ _ (R5ZEvenTerm.family k).1,keep.2 _ _ (R5ZEvenTerm.family k).2.1,
    Option.some.injEq,Option.some.injEq]
  exact Even.unique (Even.rank k) x y
end R5Z.Cantor.Queries.LiftRun.Deep
