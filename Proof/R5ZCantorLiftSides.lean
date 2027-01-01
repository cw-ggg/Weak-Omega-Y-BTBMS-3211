import R5ZCantorLiftGlobal
import R5ZSiteSweepTree
import R5ZRaiseSelfYStable
import R5ZCoverYStable
import R5ZCoverBT
import R5ZStableBTSelf
/-! Native single-head trees and the upper word of a stable head. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (yFace bFace)
open Weak (Word)
open BTBMS (Forest)
open Named (Books)

theorem sideY : Side yRun yFace Y R5ZYFirst.Native :=
  ⟨rfl,rfl,Heads.weak_model,Site.weak_source,Site.weak_support,Site.weak_graft⟩

theorem sideB : Side bRun bFace B R5ZSupportBT.Supplied :=
  ⟨rfl,rfl,Heads.ordinary_model,Site.ordinary_source,Site.ordinary_support,Site.ordinary_graft⟩

theorem singleY : SingleHead yRun yFace R5ZYFirst.Native :=
  fun _ h => ⟨R5ZYFirst.native_iff.mpr h.1,R5ZSiteSweep.rootY h⟩

theorem singleB : SingleHead bRun bFace R5ZSupportBT.Supplied :=
  fun _ h => ⟨h.1,R5ZSiteSweep.rootB h⟩

theorem stableY (x : Word) (h : yFace.real x) (b : Books Word Word) (w : List Word)
    (p : yRun.raise x = some (b,w)) : yRun.stable x = true ↔ SelfWord yRun yFace b w := by
  constructor
  · intro t
    obtain ⟨k,_,u,_,g,r,j,_⟩ := R5ZRaiseSelfY.stable_run h t
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (p.symm.trans g))
    exact ⟨k,_,rfl,r,j⟩
  rintro ⟨k,_,rfl,_,j⟩
  exact (R5ZCoverY.stable_raise_iff h p).mpr ⟨k,_,rfl,j⟩

theorem pointY (x : Word) (h : yFace.Fin x) (t : yRun.stable x = true) :
    ∃ d, yFace.dense x = some d ∧ yRun.raise x = some (⟨[],yFace.q.support x⟩,[d]) := by
  obtain ⟨k,m,d,r,g,_⟩ := R5ZRaiseSelfY.stable_run h.1 t
  have j : R5ZRaisedY.book x = ⟨[],yFace.q.support x⟩ := congrArg₂ Named.Books.mk k m
  rw [j] at g
  exact ⟨d,r,g⟩

theorem pointB (x : Forest) (h : bFace.Fin x) (t : bRun.stable x = true) :
    ∃ d, bFace.dense x = some d ∧ bRun.raise x = some (⟨[],bFace.q.support x⟩,[d]) := by
  have a := R5ZStableBT.stable_iff.mp t
  obtain ⟨d,r,g,_⟩ := R5ZStableBT.stable_run h.1 a
  obtain ⟨m,k⟩ := R5ZStableBT.books h.1.1 a.2.2.2
  have j : bFace.q.support x = R5ZBTZone.atoms x := R5ZZoneBTRun.support_exact x
  refine ⟨d,?_,(R5ZCoverBT.raise_iff.mpr ⟨?_,g⟩).2⟩
  · rw [Face.dense,shrink,j];exact (R5ZRenameBT.lowered h.1.1 r).run
  exact congrArg₂ Named.Books.mk k (m.trans j.symm)
end R5Z.Cantor.Queries.LiftRun
