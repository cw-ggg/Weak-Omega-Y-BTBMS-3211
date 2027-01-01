import R5ZCantorLiftFirst
import R5ZRaiseGridY
/-! Two more pairs of raw finite heads, by reduction to the first one. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 18000
namespace R5Z.Cantor.Queries.LiftRun
open R5ZRenameBT (least)
open Weak (Word)
open BTBMS (Forest)
open Heads (Forward Backward)
open R5ZFan (doubleRoot)

def third : Forest := .node [doubleRoot,[(1,.empty),(1,.empty)],[(1,.empty),(1,.empty)]]

open R5ZRaisedY (promote demote stage prices lifted base cut7 topped book)

theorem realY : R5ZZoneYRun.RealHead [4,7] :=
  ⟨R5ZYFirst.native_iff.mp Seven.first_head,[7],rfl,by intro x i;simp at i;omega⟩

theorem raisedY : yRun.raise [4,7] = some (⟨[],[]⟩,[[4]]) := by
  obtain ⟨ys,u,v,xs,a⟩ := stage realY
  have p : prices [4,7] = some [] := by rfl
  have b : lifted [4,7] [] = base [7] := by rfl
  obtain rfl := Option.some.inj (p.symm.trans a.price)
  have e := b.symm.trans a.body
  simp only [base,R5ZRaisedY.anchor,List.cons_append,List.nil_append,List.cons.injEq] at e
  obtain rfl : [7] = u := by simpa using e
  have l : cut7 [7] = ([],[[7]]) := by rfl
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (l.symm.trans a.cut)
  obtain ⟨ds,k,_,_,_,_,_,t⟩ := R5ZRaiseGridY.read_stage a
  have eq : ds = [[4]] := by
    cases k with
    | cons i j =>
      cases j
      obtain ⟨⟨r,rfl,_⟩,_,_,_,z⟩ := i
      simp at z;rw [z]
  rw [eq] at t
  exact t

theorem restoreY : yRun.lower ⟨[],[]⟩ [[4]] = some [4,7] := by
  obtain ⟨ds,p,_,k,_⟩ := R5ZRaiseGridY.plain realY rfl
  obtain rfl : ds = [[4]] := (Prod.mk.inj (Option.some.inj (p.symm.trans raisedY))).2
  exact k

theorem raisedB : bRun.raise second = some (⟨[],[]⟩,[least]) := by rfl

theorem letterY {f : Forward} (v : f [4] = some least) : yRun.finite bRun f [4] = some least := by
  have e : Named.heads (yRun.site.tree [4]) = [[4]] := by rfl
  rw [finite,same (g:=fun _ => some least) (by rw [e,List.forall_mem_singleton];exact v)]
  decide +kernel

theorem letterB {f : Backward} (v : f least = some [4]) : bRun.finite yRun f least = some [4] := by
  have e : Named.heads (bRun.site.tree least) = [least] := by rfl
  rw [finite,same (g:=fun _ => some [4]) (by rw [e,List.forall_mem_singleton];exact v)]
  decide +kernel

theorem stepY (r f : Forward) (v : f [4] = some least) : yRun.step bRun r f [4,7] = some second := by
  rw [step,if_neg (by decide +kernel),raisedY,Option.bind_some,act,transfer]
  simp only [List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.pure_def,Option.bind_some,letterY v]
  rfl

theorem stepB (r f : Backward) (v : f least = some [4]) : bRun.step yRun r f second = some [4,7] := by
  rw [step,if_neg (by decide +kernel),raisedB,Option.bind_some,act,transfer]
  simp only [List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.pure_def,Option.bind_some,letterB v]
  exact restoreY

theorem secondY (r : Forward) : toB r [4,7] = some second := by
  change yRun.step bRun r (yRun.run bRun r (yRun.budget [4,7])) [4,7] = _
  rw [show yRun.budget [4,7] = 5 by decide +kernel]
  exact stepY r _ (firstY r (yRun.run bRun r 4))

theorem secondB (r : Backward) : toY r second = some [4,7] := by
  change bRun.step yRun r (bRun.run yRun r (bRun.budget second)) second = _
  rw [show bRun.budget second = 5 by decide +kernel]
  exact stepB r _ (firstB r (bRun.run yRun r 4))
end R5Z.Cantor.Queries.LiftRun
