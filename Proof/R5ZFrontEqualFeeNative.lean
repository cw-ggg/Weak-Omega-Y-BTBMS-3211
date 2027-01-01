import R5ZFrontEqualFeePacket
import R5ZFrontBTGateChecks
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
namespace R5ZFrontEqualFee.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
open R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistEntry
open R5Z.HistStart.Bare (bar fee)
open R5ZStableManyBT
variable {x n k m : ℕ} {A R T : Stack} {b : Column} {D E : Forest} {s : List Key} {L : List Patch}
open R5ZStableBT R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun R5ZRaiseDescBT R5ZRaisedBT
open R5ZRenameBT (FiniteLeaves)

theorem native (k : ℕ) : Native (rooted (source k)) := by
  obtain ⟨x,a⟩ := R5ZFrontBTGate.inner_native
  let B := forest [[],leaf 0,bar 1 1]
  have b : Native B := by
    have e : B = safePrefix (forest [[],leaf 0,R5ZZoneBTRun.pair 1]) (mu B) := by
      rfl'
    rw [e];exact R5ZBTFirst.native_prefix a _
  obtain ⟨y,c⟩ := b
  have go (x : R5WReselectReview.Cut) (n : ℕ) :
      (R5PointAnchor.child x n).val.val = (expand x.val.val n).getD Tree.empty := by
    rw [R5PointAnchor.expand];rfl
  let C := forest [[],leaf 0,[(0,forest [bar 2 1])]]
  have f : (expand B 1).getD Tree.empty = C := by rfl'
  refine ⟨R5PointAnchor.child (R5PointAnchor.child y 1) (k+2),?_⟩
  rw [go,go,← c,f,BTBMS.expand,show tailLayer C = 1 by rfl']
  simp only [C,Tree.cols,rooted,bar,List.replicate_succ]
  rfl

theorem encoded (k : ℕ) : head k = forest [doubleRoot,leaf 1,bar 1 (k+3)] := by
  simp only [head,encodeHead,Tree.cols,List.tail_cons,List.map_cons,List.map_nil,
    treeMapCol_eq_map,bar,List.map_replicate];rfl

theorem stable_head (k : ℕ) : R5ZStableBT.stable (head k) = true := by
  rw [R5ZStableBT.stable_iff]
  refine ⟨by simp [encoded,Tree.cols],?_,?_,clear_succ _⟩
  · simp [encoded,Tree.cols,twice,bar,List.replicate_succ,leaf]
  rw [encoded,Tree.cols,List.tail_cons,last_iff (c:=bar 1 (k+3)) rfl]
  exact fun h => R5ZStableInflate.fixed k ((last_iff rfl).mpr h)

theorem real (k : ℕ) : RealHead (head k) := by
  obtain ⟨x,w⟩ := native k
  have eq : lift (rooted (source k)) = head k := lift_same (R5ZStableBT.stable_iff.mp (stable_head k))
  have s : Strong (rooted (source k)) := by
    apply R5ZPaste.plain_iff.mp
    simp [R5ZPaste.plain,Tree.cols,leaf,lowRoot,bar,List.replicate_succ,Tree.empty]
  have n : doubleRoot ∉ (rooted (source k)).cols := by
    simp [Tree.cols,leaf,doubleRoot,lowRoot,bar,List.replicate_succ]
  rw [w] at s n eq
  refine ⟨⟨eq ▸ lift_block ((strong_raw x).mp s).1,.inr ⟨x,s,n,eq.symm⟩⟩,?_,?_⟩
  · simp [encoded,Tree.cols,bare,leaf,bar,List.replicate_succ,Tree.empty]
  simp [encoded,Tree.cols,R5ZZoneBTRun.pair,bare,lowRoot,leaf,bar,List.replicate_succ]

open R5ZStableScanY (one)
theorem names_head (k : ℕ) : names (head k) = [one] := by
  rw [encoded,names_eq (cs:=[leaf 1,bar 1 (k+3)]) rfl,unfold_scan]
  have a : R5ZBTZone.port (leaf 1) = none := by
    cases h : R5ZBTZone.port (leaf 1) with
    | none => rfl
    | some => have t := port_iff.mp h;simp [bare,leaf,Tree.empty] at t
  rw [R5ZBTZone.step,a]
  change (R5ZBTZone.scan 3 (R5ZStableLineBT.height 2 0).cols ++ []) ++ R5ZBTZone.scan 3 [bar 1 (k+3)] = _
  rw [R5ZStableLineBT.scan_height,unfold_scan]
  change [one] ++ ((bar 1 (k+3)).flatMap (fun e => R5ZBTZone.scan 4 e.2.cols) ++ R5ZBTZone.scan 4 []) = _
  have e : R5ZBTZone.scan 4 [] = [] := by rw [unfold_scan];rfl
  rw [e,List.append_nil]
  suffices g : (bar 1 (k+3)).flatMap (fun e => R5ZBTZone.scan 4 e.2.cols) = [] by rw [g];rfl
  rw [List.flatMap_eq_nil_iff]
  intro a m;rw [(List.mem_replicate.mp m).2];exact e

theorem finite (k : ℕ) : FiniteLeaves (head k) := by
  intro a m
  obtain ⟨v,u,h⟩ := mem_atoms.mp m
  rw [names_head] at u
  obtain rfl := List.mem_singleton.mp u
  have e : R5Z.Cantor.leaves (R5Z.Cantor.BT.cnf one).term = [] := by decide +kernel
  rw [e] at h;contradiction

end R5ZFrontEqualFee.History
