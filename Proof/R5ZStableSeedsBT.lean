import R5ZCantorLiftTriple
import R5ZCantorWindow
import R5ZStableBTImage

/-! 普通种子的帽、移号、片值和稳定性。 -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace R5ZStableSeeds
open BTBMS BTBMS.Scan BTBMS.Closure
open R5TriProbe (L pairs)
open R5ZFan (doubleRoot capBT lift)
open R5ZStableBT (encodeHead decodeHead)
open R5Z.Cantor R5Z.Cantor.Queries
open R5ZBTZone (bare scan unfold_scan)

def core (k : ℕ) : List Column := List.replicate k [(2,.empty),(2,.empty)] ++ [bare 2]
def headB (k : ℕ) : Forest := .node [doubleRoot,[(1,.node (core k))]]

theorem encoded (k : ℕ) : encodeHead (L k) = headB k := by
  simp only [encodeHead,L,pairs,Tree.cols,List.tail_cons,List.map_cons,List.map_nil,
    treeMapCol_eq_map,Tree.map,treeMapCols_eq_map,List.map_append,List.map_replicate]
  rfl

theorem decoded (k : ℕ) : decodeHead (headB k) = L k := by
  rw [←encoded];exact R5ZStableBT.decode_encode rfl

theorem lifted (k : ℕ) : lift (L k) = headB k := by
  have z : capBT (.node (pairs k ++ [[(1,.empty)]])) = .node (core k) := by
    rw [R5ZFan.cap_snoc]
    simp only [pairs,List.map_replicate,treeMapCol_eq_map,List.map_cons,List.map_nil]
    rfl
  rw [lift,L,Tree.cols,List.tail_cons,R5ZFan.cap_eq]
  change Tree.node [doubleRoot,[(1,capBT (.node (pairs k ++ [[(1,.empty)]])))]] = _
  rw [z];rfl

theorem absent (k : ℕ) : doubleRoot ∉ (L k).cols := by
  simp [L,Tree.cols,doubleRoot,R5ZFan.lowRoot]

theorem stableB (k : ℕ) : R5ZStableBT.stable (headB k) = true := by
  rw [← encoded,R5ZStableBT.stable_iff]
  exact R5ZStableBT.stable_encode rfl (by simp [L,R5ZFan.rootBT]) (absent k)
    ((lifted k).trans (encoded k).symm)

theorem blocksB (k : ℕ) : ordinary.blocks (L k) = [headB k] := by
  obtain ⟨x,e,u,_⟩ := Pairs.deep k
  have h := R5ZSupportBT.high_letters ((R5ZFan.strong_raw _).mpr u) (by rw [e];exact absent k)
  have z := R5ZFan.scan_letters u.1
  rw [h,e,lifted,if_pos (by exact Nat.lt_succ_self _)] at z
  exact z

theorem supplied (k : ℕ) : R5ZSupportBT.Supplied (headB k) := by
  have a := R5ZSiteTwo.right_fixed (R5Z.Scale.seed k) (by
    change Fixed Y (Pairs.seed k);rw [Fixed,Pairs.score,R5PointWeak.seed_fixed])
  have v := (forests.valid a).2.1
  rw [blocksB] at v
  exact v _ List.mem_cons_self

theorem core_ne (k : ℕ) : core k ≠ [] := by simp [core]

theorem core_scan (k r : ℕ) : scan r (core k) = [.node [[]]] := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [show core (k+1) = [(2,.empty),(2,.empty)] :: core k by
      rw [core,List.replicate_succ,List.cons_append];rfl,unfold_scan]
    exact ih (r+1)

theorem valuesB (k : ℕ) : R5ZZoneBTRun.values (headB k) = [.node [[]]] := by
  rw [R5ZZoneBTRun.values_eq,R5ZBTZone.names,headB,Tree.cols,unfold_scan]
  change scan 1 [doubleRoot,[(1,.node (core k))]] = _
  rw [unfold_scan]
  change scan 2 [[(1,.node (core k))]] = _
  rw [unfold_scan,R5ZBTZone.step,show R5ZBTZone.port [(1,.node (core k))] = none by
    cases h : core k with
    | nil => exact (core_ne k h).elim
    | cons => rfl]
  simp only [List.flatMap_cons,List.flatMap_nil,Tree.cols,core_scan,List.append_nil]
  rfl

theorem supportB (k : ℕ) : ordinary.support (headB k) = [] := by
  rw [show ordinary.support = R5ZZoneBTRun.supportLeaves from rfl,
    R5ZZoneBTRun.supportLeaves,valuesB];rfl

open R5ZTreeBT in
theorem treeB (k : ℕ) : tree (headB k) = .node (headB k) (.tail .empty) (.tail .empty) := by
  have j : R5ZTreeBT.keep [(1,.node (core k))] = true := by
    simp [R5ZTreeBT.keep,bare,R5ZZoneBTRun.pair,Tree.empty,core_ne]
  have h : head (headB k) = headB k := by
    rw [head,headB,Tree.cols,List.takeWhile_cons,if_pos (by decide),List.takeWhile_cons,if_pos j];rfl
  have e : low (headB k) = [] := by
    rw [low,headB,Tree.cols,List.dropWhile_cons,if_pos (by decide),List.dropWhile_cons,if_pos j];rfl
  rw [tree_eq (supplied k).1,layer,e,h];rfl

theorem realB (k : ℕ) : R5ZZoneBTRun.RealHead (headB k) := by
  apply Site.ordinary_source.real _ (supplied k) _
  rw [show Site.bSite.tree = R5ZTreeBT.tree from rfl,treeB];exact List.mem_cons_self

theorem finiteB (k : ℕ) : R5ZHeadWF.bFace.Fin (headB k) := by
  refine ⟨realB k,?_⟩
  intro z m
  change z ∈ ordinary.support (headB k) at m
  rw [supportB] at m;contradiction
end R5ZStableSeeds
