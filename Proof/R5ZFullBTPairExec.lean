import R5ZFullBTPairPut
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFullBTPair
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT
open R5ZStableInflate (BTree BPacket RootTop)
open R5ZStableCrownBT
open R5ZStableLineBT (count scan_count doubles plainBit plain_iff)
open R5ZStableScanY (plain one)

/-- 从首费逐列数双宿主，从末费读空或单裸，逐槽复核全部实父。 -/
def inspect (D : Forest) (a : Column) (build : ℕ → Bool → Forest) : Option (ℕ × Bool) :=
  let H := ((D.cols[1]?.getD [])[0]?.map Prod.snd).getD Tree.empty
  let G := (a[1]?.map Prod.snd).getD Tree.empty
  let k := doubles H - 1
  let p := decide (G ≠ Tree.empty)
  if D = build k p then some (k,p) else none

def rawIndex (D : Forest) := inspect D (D.cols[1]?.getD []) original
def tableIndex (J : Forest) := inspect J (J.cols[2]?.getD []) table

/-- 同时复核两次 split 的标准双宿主、空低包、次数和末费值。 -/
def treeIndex : List BTree → Option (ℕ × Bool)
  | [.mk (.odd 0 [(0,.mk xs a)] [.mk (.odd 1 [(1,.mk ys b),(1,.mk [] v)] []) (.mk [] c)]) (.mk [] d)] =>
    if a = Tree.empty ∧ b = Tree.empty ∧ c = Tree.empty ∧ d = Tree.empty ∧
        xs.all plainBit ∧ ys.all plainBit ∧ 0 < count xs ∧ count xs = count ys ∧
        (v = Tree.empty ∨ v = one) then some (count xs - 1,decide (v ≠ Tree.empty)) else none
  | _ => none

variable {J E : Forest} {ts : List BTree} {k : ℕ} {p : Bool}

theorem measured (k : ℕ) : doubles (pureH 1 k) = k+1 := by
  rw [doubles,Tree.cols,List.takeWhile_replicate,if_pos (decide_eq_true rfl),List.length_replicate]

theorem bit (p : Bool) (u : ℕ) : decide (lastH u p ≠ Tree.empty) = p := by
  cases p <;> rfl

theorem found {D : Forest} {a : Column} {f : ℕ → Bool → Forest}
    (h : inspect D a f = some (k,p)) : D = f k p := by
  unfold inspect at h;dsimp only at h;split at h
  · next e => cases h;exact e
  contradiction

theorem raw_iff : rawIndex E = some (k,p) ↔ E = original k p := by
  refine ⟨found,?_⟩;rintro rfl
  change (if original k p = original (doubles (pureH 1 k) - 1) (decide (lastH 1 p ≠ Tree.empty))
    then some (doubles (pureH 1 k) - 1,decide (lastH 1 p ≠ Tree.empty)) else none) = _
  rw [measured,bit,Nat.add_sub_cancel,if_pos rfl]

theorem table_iff : tableIndex J = some (k,p) ↔ J = table k p := by
  refine ⟨found,?_⟩;rintro rfl
  change (if table k p = table (doubles (pureH 1 k) - 1) (decide (lastH 2 p ≠ Tree.empty))
    then some (doubles (pureH 1 k) - 1,decide (lastH 2 p ≠ Tree.empty)) else none) = _
  rw [measured,bit,Nat.add_sub_cancel,if_pos rfl]

theorem tree_iff : treeIndex ts = some (k,p) ↔ ts = trees k p := by
  constructor
  · unfold treeIndex;split
    · split
      · next xs a ys b v c d ok =>
        obtain ⟨rfl,rfl,rfl,rfl,m,n,h,l,t⟩ := ok
        have e := all_paid (fun _ i => plain_iff.mp (List.all_eq_true.mp m _ i))
        have f := all_paid (fun _ i => plain_iff.mp (List.all_eq_true.mp n _ i))
        intro r;obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj r)
        have g : v = value (decide (v ≠ Tree.empty)) := by rcases t with rfl|rfl <;> rfl
        rw [←l] at f
        unfold trees pair
        rw [Nat.sub_add_cancel h,←g,←e,f.trans e.symm]
      intro h;contradiction
    intro h;contradiction
  rintro rfl
  have m : (List.replicate (k+1) (plain (Tree.empty : Forest))).all plainBit = true :=
    List.all_eq_true.mpr fun _ i => plain_iff.mpr (List.mem_replicate.mp i).2
  rw [trees,pair];rw [treeIndex,scan_count,m]
  cases p <;> simp [value,one,Tree.empty]

def inflate (E : Forest) := (rawIndex E).map (fun i => table i.1 i.2)
def deflate (J : Forest) := (tableIndex J).map (fun i => original i.1 i.2)
def readBT (J : Forest) := (tableIndex J).map (fun i => trees i.1 i.2)
def writeBT (ts : List BTree) := (treeIndex ts).map (fun i => table i.1 i.2)

def read (d : Forest) :=
  let E := decodeHead d
  if encodeHead E = d then (inflate E).bind readBT else none

def write (ts : List BTree) := ((writeBT ts).bind deflate).map encodeHead

theorem readBT_spec : readBT J = some ts ↔ ReadBT J ts := by
  rw [readBT,Option.map_eq_some_iff,read_range]
  simp only [Prod.exists,table_iff,eq_comm (a:=trees _ _)]

theorem writeBT_spec : writeBT ts = some J ↔ WriteBT ts J := by
  rw [writeBT,Option.map_eq_some_iff,write_range]
  simp only [Prod.exists,tree_iff,eq_comm (a:=table _ _),and_comm]

theorem read_packet (k : ℕ) (p : Bool) : ReadBT (table k p) ts ↔ ts = trees k p := by
  rw [←readBT_spec,readBT,table_iff.mpr (rfl : table k p = table k p),Option.map_some,Option.some.injEq,eq_comm]

theorem write_packet (k : ℕ) (p : Bool) : WriteBT (trees k p) J ↔ J = table k p := by
  rw [←writeBT_spec,writeBT,tree_iff.mpr (rfl : trees k p = trees k p),Option.map_some,Option.some.injEq,eq_comm]

theorem inflate_spec : inflate E = some J ↔ (∃ k p, E = original k p) ∧ Inflate E J := by
  rw [inflate,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨k,p⟩,h,rfl⟩;rw [raw_iff.mp h];exact ⟨⟨k,p,rfl⟩,(passes k p).1⟩
  rintro ⟨⟨k,p,rfl⟩,t⟩
  rw [← decoded] at t
  exact ⟨(k,p),raw_iff.mpr rfl,((inflate_iff k p J).mp t).symm⟩

theorem deflate_spec : deflate J = some E ↔ (∃ k p, J = table k p) ∧ Deflate J E := by
  rw [deflate,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨k,p⟩,h,rfl⟩;rw [table_iff.mp h];exact ⟨⟨k,p,rfl⟩,(passes k p).2⟩
  rintro ⟨⟨k,p,rfl⟩,t⟩
  exact ⟨(k,p),table_iff.mpr rfl,((deflate_iff k p E).mp t).symm⟩

theorem read_head (k : ℕ) (p : Bool) : read (head k p) = some (trees k p) := by
  rw [read,decoded,if_pos rfl,inflate,raw_iff.mpr (rfl : original k p = original k p),Option.map_some,
    Option.bind_some,readBT_spec];exact packet_read k p

theorem write_trees (k : ℕ) (p : Bool) : write (trees k p) = some (head k p) := by
  rw [write,writeBT_spec.mpr (packet_write k p),Option.bind_some,deflate_spec.mpr
    ⟨⟨k,p,rfl⟩,(passes k p).2⟩];rfl
end R5ZFullBTPair
