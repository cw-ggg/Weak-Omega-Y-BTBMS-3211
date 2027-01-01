import R5ZStableLineBTPass
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZStableLineBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT
open R5ZStableInflate (BTree BPacket RootTop)
open R5ZStableCrownBT
open R5TriProbe (L)
open R5ZStableScanY (plain unitTree one)

abbrev trees (k : ℕ) : List BTree := [unitTree Tree.empty one k]

/-- child 中从 z=1 起数连续双裸，余串交给 packet。 -/
def doubles (H : Forest) := (H.cols.takeWhile (fun c => decide (c = bar 1 2))).length

/-- split 只检查头号，与 C++ 的 countDelta 相同。 -/
def count (xs : List BTree) := (xs.takeWhile fun t => match t with
  | .mk tip _ => tip.k == R5ZTipStruct.doubleHost).length

theorem scan_doubles (k : ℕ) : doubles (height 1 k) = k := by
  rw [doubles,height,Tree.cols,List.takeWhile_append_of_pos]
  · simp [bar,List.replicate_succ]
  intro a m;rw [(List.mem_replicate.mp m).2];exact decide_eq_true rfl

theorem scan_count (k : ℕ) : count (List.replicate k (plain Tree.empty)) = k := by
  rw [count,List.takeWhile_replicate,if_pos (by rfl),List.length_replicate]

/-- 单根单费，首槽正高时补两裸。价的余串恰一裸，packet 把该列换成空列。 -/
def ReadBT (J : Forest) (ts : List BTree) : Prop := ∃ H j i,
  J = forest [[],[(0,H)]] ∧ H ≠ Tree.empty ∧ Pad 0 [(0,H)] 0 [(0,H)] ∧
  j = [0].idxOf (0:ℕ) ∧ i = ([0].take (j+1)).idxOf (0:ℕ) ∧
  H.cols.drop (doubles H) = [bar 1 1] ∧
  ts = [.mk (.odd j [(i,.mk (List.replicate (doubles H) (plain Tree.empty)) (.node [[]]))] [])
      (.mk [] Tree.empty)] ∧ 2*j+1 = 1

/-- 单费正值分支。拆出双宿主后没有孩子，children 把空列换回单裸。
    余值非空，故要从初始两裸反复比较同父末槽。 -/
def WriteBT (ts : List BTree) (J : Forest) : Prop := ∃ (xs : List BTree) (p : ℕ) (H : Forest) (a : Column),
  ts = [.mk (.odd 0 [(0,.mk xs (.node [[]]))] []) (.mk [] Tree.empty)] ∧
  ([0].take 1)[0]? = some p ∧ (∀ t ∈ xs, t = plain Tree.empty) ∧ xs.drop (count xs) = [] ∧
  H = forest (List.replicate (count xs) (bar 1 2) ++ [bar 1 1]) ∧
  Prune p H (bar 0 2) a ∧ J = forest [[],a ++ [(p,H)]]

variable {J : Forest} {ts : List BTree}

theorem residue (k : ℕ) : (height 1 k).cols.drop k = [bar 1 1] := by
  rw [height,Tree.cols,List.drop_append_of_le_length (by simp),List.drop_replicate,Nat.sub_self];rfl

theorem read_packet (k : ℕ) : ReadBT (L k) ts ↔ ts = trees k := by
  constructor
  · rintro ⟨H,j,i,e,_,_,rfl,rfl,_,rfl,_⟩
    have h : H = height 1 k := (Prod.mk.inj (List.cons.inj (List.cons.inj
      (List.cons.inj (Tree.node.inj e)).2).1).1).2.symm
    rw [h,scan_doubles];rfl
  rintro rfl
  exact ⟨height 1 k,0,0,rfl,ne _ _,.zero (ne _ _),rfl,rfl,
    by rw [scan_doubles,residue],by rw [scan_doubles];rfl,rfl⟩

theorem trim (k : ℕ) : Prune 0 (height 1 k) (bar 0 2) [] := by
  have h := Forest.empty_lt (ne 1 k)
  exact .pop (a:=[(0,Tree.empty)]) ⟨rfl,h⟩ (.pop (a:=[]) ⟨rfl,h⟩ (.stop (by simp)))

theorem write_packet (k : ℕ) : WriteBT (trees k) J ↔ J = L k := by
  constructor
  · rintro ⟨xs,p,H,a,h,e,_,_,rfl,t,rfl⟩
    obtain rfl : p = 0 := (Option.some.inj e.symm)
    have b : xs = List.replicate k (plain Tree.empty) := by
      simp [trees,unitTree,one] at h;exact h.symm
    rw [b,scan_count] at t ⊢
    rw [t.unique (trim k)];rfl
  rintro rfl
  refine ⟨List.replicate k (plain Tree.empty),0,height 1 k,[],rfl,rfl,fun _ m => (List.mem_replicate.mp m).2,?_,?_,trim k,rfl⟩
  · rw [scan_count,List.drop_replicate,Nat.sub_self];rfl
  rw [scan_count];rfl

end R5ZStableLineBT
