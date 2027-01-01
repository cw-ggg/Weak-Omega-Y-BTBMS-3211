import R5ZSelfPassBTTable
import R5ZChainLong
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZSelfPassBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZBTZone R5ZZoneBTRun
open R5ZStableBT R5ZRaiseDescBT R5ZRaisedBT
open R5ZSupportBT (Native Supplied joinLetters)
open R5Z.Cantor R5Z.Cantor.Queries
open R5ZStableScanY (one)
open R5TriProbe (A follow)
open R4Validity (enc enc_node enc_empty col cell)
open R5WReselectReview (point)

abbrev path : List ℕ := [1,1,0,0,1,1,0,1,2,1]

open TBMS.Native in
theorem spelled : enc B₀ = (Expr.nil.snoc .nil).snoc
    (((TBMS.Native.Column.nil.snoc 1 (Expr.nil.snoc ((TBMS.Native.Column.nil.snoc 2 .nil).snoc 2 .nil))).snoc
      1 (Expr.nil.snoc (TBMS.Native.Column.nil.snoc 2 .nil))).snoc 1 .nil) := by
  simp only [B₀,pay,R5ZFullBTPair.row,R5ZFullBTPair.pureH,R5ZFullBTPair.lastH,
    R5Z.HistStart.Bare.bar,List.cons_append,List.nil_append,if_true,
    enc_node,col,cell,enc_empty,List.map_cons,List.map_nil,List.replicate_succ,List.replicate_zero]
  rfl

theorem route : follow (A 1 2) path = some B₀ := by
  apply (R5TriProbe.decode (R5TriProbe.children 1 1).1 _).1
  rw [spelled]
  simp only [A,R5TriProbe.pairs,enc_node,col,cell,enc_empty,List.map_cons,List.map_nil,
    List.replicate_succ,List.replicate_zero]
  decide +kernel

theorem native : Native B₀ := by
  exact ⟨_,Option.some.inj (route.symm.trans (R5ZChain.Path.run (R5TriProbe.child 1 1) path))⟩

theorem original : IsStd B₀ ∧ B₀ < point.val := by
  obtain ⟨x,e⟩ := native
  rw [e];exact ⟨x.val.property,x.property⟩

theorem distinct : B₀ ≠ .node [[],[(0,.node [[(1,.empty),(1,.empty)],[(1,.empty)]]),(0,.empty)]] := by
  decide +kernel

theorem decoded : decodeHead H = B₀ := decode_encode rfl
theorem encoded : H = .node [doubleRoot,pay 1] := by decide +kernel
theorem stable_head : stable H = true := by decide +kernel
theorem absent : doubleRoot ∉ B₀.cols := by decide +kernel
theorem strong : Strong B₀ := R5ZPaste.plain_iff.mp (by decide +kernel)
theorem lifted : lift B₀ = H := lift_same (R5ZStableBT.stable_iff.mp stable_head)

theorem supplied : Supplied H := by
  obtain ⟨x,g⟩ := native
  have l := lifted
  have s := strong
  have n := absent
  rw [g] at l s n
  exact ⟨l ▸ lift_block ((strong_raw x).mp s).1,.inr ⟨x,s,n,l.symm⟩⟩

theorem real : RealHead H := ⟨supplied,by decide +kernel,by decide +kernel⟩
theorem names_head : names H = [one] := by decide +kernel

theorem finite : R5ZRenameBT.FiniteLeaves H := by
  intro a m
  obtain ⟨v,u,h⟩ := mem_atoms.mp m
  rw [names_head] at u
  obtain rfl := List.mem_singleton.mp u
  have e : leaves (BT.cnf one).term = [] := by decide +kernel
  rw [e] at h;contradiction

theorem blocksB : ordinary.blocks B₀ = [H] := by
  obtain ⟨x,g⟩ := native
  have s := strong
  have n := absent
  rw [g] at s n
  have a := scan_letters ((strong_raw x).mp s).1
  rw [R5ZSupportBT.high_letters s n,←g,lifted,if_pos (by exact Nat.lt_succ_self _)] at a
  exact a

theorem restore : joinLetters [H] = B₀ := by
  rw [←blocksB]
  obtain ⟨x,g⟩ := native
  have s := strong
  rw [g] at s ⊢
  exact R5ZSupportBT.join_scan s

theorem supportB : ordinary.support H = [] := by
  change supportLeaves H = []
  rw [supportLeaves,values_eq,names_head];rfl

theorem callsB : ordinary.calls B₀ = [] := by
  change (ordinary.blocks B₀).flatMap ordinary.support = []
  rw [blocksB,List.flatMap_singleton,supportB]
end R5ZSelfPassBT
