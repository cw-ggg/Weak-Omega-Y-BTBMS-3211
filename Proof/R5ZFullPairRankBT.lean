import R5ZFullPairRankNative
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZFullPairRank
open BTBMS BTBMS.Scan BTBMS.Closure
open R5Z.Cantor R5Z.Cantor.Queries
open R5ZFan (doubleRoot lift capBT capCol tip)
open R5ZStableBT (encodeHead decodeHead)
open R5ZBTZone (scan unfold_scan)

def headB (k : ℕ) (p : Bool) : Forest := .node [doubleRoot,row 1 k p]

theorem leaf (k : ℕ) (p : Bool) : R5ZFan.leaf (target k p) := by
  refine ⟨⟨?_,?_⟩,by simp [target,R5ZFan.rootBT]⟩
  · rw [R5Global.Level.RawClean,spelled]
    simp [TBMS.Native.one,TBMS.Native.Expr.columns]
  simp [target,Tree.cols,row,List.replicate_succ,R5ZFan.lowRoot,pair,Tree.empty]

theorem fixedB (k : ℕ) (p : Bool) : Fixed B (target k p) := by
  rw [Fixed,←raw,b_score]
  exact (R5ZFan.leaf_iff _).mp (by rw [raw];exact leaf k p)

theorem absent (k : ℕ) (p : Bool) : doubleRoot ∉ (target k p).cols := by
  simp [target,Tree.cols,row,List.replicate_succ,doubleRoot,R5ZFan.lowRoot,pair,Tree.empty]

theorem encoded (k : ℕ) (p : Bool) : encodeHead (target k p) = headB k p := by
  simp only [encodeHead,target,headB,row,Tree.cols,List.tail_cons,List.map_cons,List.map_nil,
    treeMapCol_eq_map,List.map_append,List.map_replicate]
  cases p <;> rfl

theorem lifted (k : ℕ) (p : Bool) : lift (target k p) = headB k p := by
  have a : ¬ R5ZFan.Keep (List.replicate (k+1) (pair 0)) := by
    simp [R5ZFan.Keep,List.replicate_succ,pair,Tree.empty]
  rw [lift,target,Tree.cols,List.tail_cons,R5ZFan.cap_eq]
  change Tree.node [doubleRoot,capCol capBT (row 0 k p)] = _
  rw [row,R5ZFan.cap_col,tip,if_neg (fun h => a h.1),treeMapCol_eq_map,List.map_replicate]
  cases p <;> rfl

theorem stableB (k : ℕ) (p : Bool) : R5ZStableBT.stable (headB k p) = true := by
  rw [←encoded,R5ZStableBT.stable_iff]
  exact R5ZStableBT.stable_encode rfl (leaf k p).2 (absent k p)
    ((lifted k p).trans (encoded k p).symm)

theorem blocksB (k : ℕ) (p : Bool) : ordinary.blocks (target k p) = [headB k p] := by
  have s : R5ZFan.Strong (dst k p).val.val := by rw [raw];exact (leaf k p).1
  have z := R5ZFan.scan_letters ((R5ZFan.strong_raw _).mp s).1
  rw [R5ZSupportBT.high_letters s (by rw [raw];exact absent k p),raw,lifted,if_pos (by exact Nat.lt_succ_self _)] at z
  exact z

theorem supplied (k : ℕ) (p : Bool) : R5ZSupportBT.Supplied (headB k p) := by
  have v := (forests.valid (fixedB k p)).2.1
  rw [blocksB] at v
  exact v _ List.mem_cons_self

theorem valuesB (k : ℕ) (p : Bool) : R5ZZoneBTRun.values (headB k p) =
    if p then [.node [[]]] else [] := by
  have h : ∀ m, (List.replicate m (pair 1)).flatMap (fun e => scan 3 e.2.cols) = [] := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ,List.flatMap_cons,ih];rfl
  rw [R5ZZoneBTRun.values_eq,R5ZBTZone.names,headB,Tree.cols,unfold_scan]
  change scan 1 [doubleRoot,row 1 k p] = _
  rw [unfold_scan]
  change scan 2 [row 1 k p] = _
  rw [unfold_scan,R5ZBTZone.step,show R5ZBTZone.port (row 1 k p) = none by
    rw [row,List.replicate_succ,List.cons_append];rfl]
  change (row 1 k p).flatMap (fun e => scan 3 e.2.cols) ++ scan 3 [] = _
  rw [row,List.flatMap_append,h]
  cases p <;> rfl

theorem supportB (k : ℕ) (p : Bool) : ordinary.support (headB k p) = [] := by
  rw [show ordinary.support = R5ZZoneBTRun.supportLeaves from rfl,
    R5ZZoneBTRun.supportLeaves,valuesB];cases p <;> rfl

open R5ZTreeBT in
theorem treeB (k : ℕ) (p : Bool) : tree (headB k p) = .node (headB k p) (.tail .empty) (.tail .empty) := by
  have j : keep (row 1 k p) = true := by
    simp [R5ZTreeBT.keep,row,List.replicate_succ,pair,R5ZBTZone.bare,R5ZZoneBTRun.pair,Tree.empty]
  have h : head (headB k p) = headB k p := by
    rw [head,headB,Tree.cols,List.takeWhile_cons,if_pos (by decide),List.takeWhile_cons,if_pos j];rfl
  have e : low (headB k p) = [] := by
    rw [low,headB,Tree.cols,List.dropWhile_cons,if_pos (by decide),List.dropWhile_cons,if_pos j];rfl
  rw [tree_eq (supplied k p).1,layer,e,h];rfl

theorem realB (k : ℕ) (p : Bool) : R5ZZoneBTRun.RealHead (headB k p) := by
  apply Site.ordinary_source.real _ (supplied k p) _
  rw [show Site.bSite.tree = R5ZTreeBT.tree from rfl,treeB];exact List.mem_cons_self

theorem finiteB (k : ℕ) (p : Bool) : R5ZHeadWF.bFace.Fin (headB k p) := by
  refine ⟨realB k p,?_⟩
  intro z m
  change z ∈ ordinary.support (headB k p) at m
  rw [supportB] at m;contradiction
end R5ZFullPairRank
