import R5ZCantorLiftFrontierExample
import R5ZEvenY
import R5ZEvenBTSwap
import R5ZSiteSweepTree
/-! The three bare slots form one root. Each following pair uses the same
second parent. The ordinary side is native for every number of such pairs. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
namespace R5Z.Cantor.Queries.LiftRun.Even
open R5ZEvenBT (table head trees weakTrees)
open R5ZFullPairRank (Single)
open Weak (Word)
open BTBMS (Forest)

def letter (k : ℕ) : Word := 4 :: 8 :: List.replicate k 13
def input (k : ℕ) : Word := R5ZZoneYRun.fullHead (letter k)

theorem source (p : Bool) : Single (input p.toNat) (letter p.toNat) := by
  obtain ⟨_,_,f,_⟩ := R5ZEvenY.external p
  obtain ⟨_,h,s,_,a,i,_⟩ := R5ZEvenY.domain p (fun _ => none)
  have t : Single (R5ZEvenY.original p) (R5ZEvenY.head p) := ⟨f,i,h,s,a⟩
  cases p <;> exact t

theorem target (k : ℕ) : Full.Native (table k) (R5ZEvenBT.head k) := by
  have h := R5ZEvenBT.real k
  refine ⟨?_,R5ZEvenBT.blocks k,h,R5ZEvenBT.stable_head k,R5ZSiteSweep.rootB h,R5ZEvenBT.support k⟩
  obtain ⟨x,e⟩ := R5ZEvenBT.native k
  rw [Fixed,e,b_score]
  exact (R5ZFan.leaf_iff _).mp (by rw [←e];exact ⟨R5ZEvenBT.strong k,by simp [R5ZEvenBT.table,R5ZEvenBT.rows,R5ZFan.rootBT]⟩)

theorem strict : StrictMono input := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact List.Lex.cons (.cons (.cons (.cons (R5ZEvenBT.longer k _))))
end R5Z.Cantor.Queries.LiftRun.Even
