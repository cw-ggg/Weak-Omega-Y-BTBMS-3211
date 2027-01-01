import R5ZTermOuter
import R5ZEvenTermFamily

namespace R5ZTermOuter.Checks
open R5Z.Cantor.Queries
open LiftRun
open R5ZEvenBT (table)
set_option maxHeartbeats 2400000

def full : Budget Full.yPort Full.bPort :=
  ⟨R5ZFullTerm.depthY,R5ZFullTerm.depthB,R5ZFullTerm.enoughY,R5ZFullTerm.enoughB⟩

def tower : Budget Tower.yPort Tower.bPort :=
  ⟨R5ZFullTerm.depthY,R5ZFullTerm.depthB,fun h => R5ZTowerTerm.enoughY h.1,
    fun h => R5ZTowerTerm.enoughB h.1⟩

def even : Budget (Even.yPort R5ZEvenFamily.readMany) Even.bPort :=
  ⟨R5ZEvenTerm.depthY,R5ZEvenTerm.depthB,fun h => R5ZEvenTerm.enoughY h.1,
    fun h => R5ZEvenTerm.enoughB h.1⟩

theorem full_budgets : budgetY full = R5ZFullTerm.budgetY ∧ budgetBT full = R5ZFullTerm.budgetBT :=
  ⟨rfl,rfl⟩

theorem tower_eq : decideY tower = R5ZTowerTerm.decideY ∧ decideBT tower = R5ZTowerTerm.decideBT :=
  ⟨rfl,rfl⟩

theorem even_eq : decideY even = R5ZEvenTerm.decideY ∧ decideBT even = R5ZEvenTerm.decideBT :=
  ⟨rfl,rfl⟩

theorem family (k : ℕ) : decideY even (Even.input k) = some (table k) ∧
    decideBT even (table k) = some (Even.input k) :=
  ⟨(R5ZEvenTerm.family k).1,(R5ZEvenTerm.family k).2.1⟩
end R5ZTermOuter.Checks
