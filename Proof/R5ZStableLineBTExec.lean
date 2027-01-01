import R5ZStableLineBTPacket
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZStableLineBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT
open R5ZStableInflate (BTree BPacket RootTop)
open R5ZStableCrownBT
open R5TriProbe (L)
open R5ZStableScanY (plain one)

/-- 从实列取高，连续双裸数即付费孩子数。除这一串外须恰余一个单裸。 -/
def tableIndex (D : Forest) : Option ℕ :=
  let H := (((D.cols[1]?.getD [])[0]?).map Prod.snd).getD Tree.empty
  let k := doubles H
  if D = forest [[],[(0,H)]] ∧ H.cols.drop k = [bar 1 1] then some k else none

def headIndex (d : Forest) : Option ℕ :=
  let D := decodeHead d
  if encodeHead D = d then tableIndex D else none

/-- 写树仅接收标准的双宿主（空低包），不吞掉多余数据。 -/
def plainBit : BTree → Bool
  | .mk .dual (.mk [] v) => decide (v = Tree.empty)
  | _ => false

def treeIndex : List BTree → Option ℕ
  | [.mk (.odd 0 [(0,.mk xs v)] []) (.mk [] w)] =>
    if v = one ∧ w = Tree.empty ∧ xs.all plainBit then some (count xs) else none
  | _ => none

/-- 物理三遍在已检出的单列分支上消去，正向按 up 添双宿主，逆向按 split 拆开。 -/
def read (d : Forest) : Option (List BTree) := (headIndex d).map trees

def write (ts : List BTree) : Option Forest := (treeIndex ts).map head

variable {d D : Forest} {k : ℕ} {ts : List BTree}

theorem scan_spec {H : Forest} (e : H.cols.drop (doubles H) = [bar 1 1]) : H = height 1 (doubles H) := by
  let f := fun c => decide (c = bar 1 2)
  have t : H.cols.take (doubles H) = List.replicate (doubles H) (bar 1 2) := by
    rw [doubles,← List.prefix_iff_eq_take.mp (List.takeWhile_prefix (l:=H.cols) f)]
    exact List.eq_replicate_iff.mpr ⟨rfl,fun c m => of_decide_eq_true (List.all_eq_true.mp (List.all_takeWhile (l:=H.cols) (p:=f)) c m)⟩
  apply cols_inj
  exact (List.take_append_drop (doubles H) H.cols).symm.trans (congrArg₂ List.append t e)

theorem table_iff : tableIndex D = some k ↔ D = L k := by
  constructor
  · unfold tableIndex;dsimp only
    split
    · next h =>
      intro u;rw [← Option.some.inj u]
      exact h.1.trans (congrArg (fun H => forest [[],[(0,H)]]) (scan_spec h.2))
    intro u;contradiction
  rintro rfl
  change (if L k = forest [[],[(0,height 1 k)]] ∧ (height 1 k).cols.drop (doubles (height 1 k)) = [bar 1 1]
    then some (doubles (height 1 k)) else none) = _
  rw [scan_doubles,if_pos ⟨rfl,residue k⟩]

theorem head_iff : headIndex d = some k ↔ d = head k := by
  unfold headIndex;dsimp only
  constructor
  · split
    · next e => intro h;rw [← e,table_iff.mp h]
    intro h;contradiction
  rintro rfl;rw [decoded,if_pos rfl,table_iff]

theorem plain_iff {t : BTree} : plainBit t = true ↔ t = plain Tree.empty := by
  unfold plainBit;split
  · simp [plain]
  next h => exact iff_of_false (by simp) (by rintro rfl;exact h _ rfl)

theorem tree_iff : treeIndex ts = some k ↔ ts = trees k := by
  constructor
  · unfold treeIndex;split
    · next xs v w =>
      split
      · next e =>
        obtain ⟨rfl,rfl,m⟩ := e
        have h : xs = List.replicate xs.length (plain Tree.empty) := List.eq_replicate_iff.mpr
          ⟨rfl,fun t a => plain_iff.mp (List.all_eq_true.mp m t a)⟩
        rw [h,scan_count];intro j;rw [← Option.some.inj j];rfl
      intro h;contradiction
    intro h;contradiction
  rintro rfl
  have q : (List.replicate k (plain Tree.empty)).all plainBit = true := by
    exact List.all_eq_true.mpr fun t m => plain_iff.mpr (List.mem_replicate.mp m).2
  rw [trees,R5ZStableScanY.unitTree,treeIndex,if_pos ⟨rfl,rfl,q⟩,scan_count]

theorem read_head (k : ℕ) : read (head k) = some (trees k) := by
  rw [read,head_iff.mpr (rfl : head k = head k)];rfl

theorem write_trees (k : ℕ) : write (trees k) = some (head k) := by
  rw [write,tree_iff.mpr (rfl : trees k = trees k)];rfl

theorem read_range : read d = some ts ↔ ∃ k, d = head k ∧ ts = trees k := by
  rw [read,Option.map_eq_some_iff];simp only [head_iff,eq_comm (a:=trees _)]

theorem write_range : write ts = some d ↔ ∃ k, d = head k ∧ ts = trees k := by
  rw [write,Option.map_eq_some_iff];simp only [tree_iff,eq_comm (a:=head _),and_comm]

theorem tree_injective : Function.Injective trees := fun i _ h =>
  Option.some.inj ((tree_iff.mpr (rfl : trees i = trees i)).symm.trans (tree_iff.mpr h))

theorem head_injective : Function.Injective head := fun i _ h =>
  Option.some.inj ((head_iff.mpr (rfl : head i = head i)).symm.trans (head_iff.mpr h))

end R5ZStableLineBT
