import R5ZFullTowerPacketWidth
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFullTowerPacket
open BTBMS R5Z R5Z.HistStart.Bare
open R5Z.PhysBT (forest Stack below)
open R5ZStableInflate (BPacket BTree Charges)
open R5ZStableCrownBT (Pad Prune Smaller)
open R5ZStableScanY (plain one charged grade)
open R5ZStableLineBT (count plainBit plain_iff)
open R5ZFullPairRank (pair endSlot row)
open R5ZFullReadY (forestB delta vacuum tower tower_succ batchFee)

/-- 链分支的读图与写图本身均不要求层宽随深度递增。 -/
def RawRead (J : Forest) (ts : List BTree) : Prop :=
  ∃ t, J = forest ([]::t) ∧ Reads 1 0 [0] t ts ∧ ∀ a ∈ ts, grade a = 1

def RawWrite (ts : List BTree) (J : Forest) : Prop :=
  ∃ t, J = forest ([]::t) ∧ Writes 1 0 [0] ts t

def scanTable (J : Forest) : Option (List BTree) := do
  let []::t := J.cols | none
  let ts ← packet t.length 1 0 [0] t
  guard (ts.all fun a => grade a == 1)
  return ts

def emitTable (fuel : ℕ) (ts : List BTree) : Option Forest :=
  (put fuel 1 0 [0] ts).map (fun t => forest ([]::t))

variable {ts : List BTree} {J : Forest} {fuel k : ℕ}

theorem RawRead.run (a : RawRead J ts) : scanTable J = some ts := by
  obtain ⟨t,rfl,r,g⟩ := a
  have q : (ts.all fun a => grade a == 1) = true :=
    List.all_eq_true.mpr fun x m => beq_iff_eq.mpr (g x m)
  simp only [scanTable,Tree.cols,guard,r.run,Option.bind_eq_bind,Option.bind_some,q,
    if_true,Option.pure_def]

theorem raw_read (k : ℕ) : RawRead (table k) (forestB (k+2)) := by
  refine ⟨rows 0 (k+1),rfl,read_branch (i:=0) (m:=k+1) (n:=k+2) (by omega) (by omega),?_⟩
  intro a m
  rw [forestB,tower_succ] at m
  rw [List.mem_singleton.mp m];rfl

theorem raw_write (k : ℕ) : RawWrite (forestB (k+2)) (table k) :=
  ⟨rows 0 (k+1),rfl,write_branch (i:=0) (m:=k+1) (n:=k+2) (by omega) (by omega)⟩

theorem read_packet (k : ℕ) : RawRead (table k) ts ↔ ts = forestB (k+2) := by
  refine ⟨fun h => Option.some.inj (h.run.symm.trans (raw_read k).run),?_⟩
  rintro rfl;exact raw_read k

theorem write_packet (k : ℕ) : RawWrite (forestB (k+2)) J ↔ J = table k := by
  constructor
  · rintro ⟨t,rfl,w⟩
    obtain ⟨u,e,r⟩ := raw_write k
    rw [e,w.unique r]
  rintro rfl;exact raw_write k

theorem scan_table (k : ℕ) : scanTable (table k) = some (forestB (k+2)) := (raw_read k).run

theorem emit_table (b : k+2 ≤ fuel) : emitTable fuel (forestB (k+2)) = some (table k) := by
  have w : Writes 1 0 [0] (forestB (k+2)) (rows 0 (k+1)) :=
    write_branch (i:=0) (m:=k+1) (n:=k+2) (by omega) (by omega)
  rw [emitTable,w.run (by rw [rows_length];exact b)];rfl

/-- 精确限制成功域的两个包装。检查只决定放行或拒绝，不参与生成返回值。 -/
def readBT (J : Forest) : Option (List BTree) :=
  if lines J.cols.tail 0 then scanTable J else none

def writeBT (fuel : ℕ) (ts : List BTree) : Option Forest :=
  if (measure fuel 0 ts).isSome then emitTable fuel ts else none

def ReadBT (J : Forest) (ts : List BTree) : Prop := lines J.cols.tail 0 ∧ RawRead J ts

def WriteBT (ts : List BTree) (J : Forest) : Prop := (∃ f m, measure f 0 ts = some m) ∧ RawWrite ts J

theorem lines_root (t : Stack) : lines t 0 = true ↔ ∃ k, t = rows 0 (k+1) := by
  rw [lines_iff];constructor
  · rintro ⟨(_|k),h,e⟩
    · omega
    exact ⟨k,e⟩
  rintro ⟨k,rfl⟩;exact ⟨k+1,by omega,rfl⟩

theorem width_root : (measure fuel 0 ts).isSome ↔ ∃ k, k+2 ≤ fuel ∧ ts = forestB (k+2) := by
  rw [Option.isSome_iff_exists];constructor
  · rintro ⟨(_|k),g⟩
    · have := (measure_sound g).2.1;omega
    obtain ⟨b,_,e⟩ := measure_sound g
    rw [Nat.zero_add] at e
    exact ⟨k,b,e⟩
  rintro ⟨k,b,rfl⟩
  exact ⟨k+1,measured (i:=0) (m:=k+1) (n:=k+2) (by omega) (by omega) b⟩

end R5ZFullTowerPacket
