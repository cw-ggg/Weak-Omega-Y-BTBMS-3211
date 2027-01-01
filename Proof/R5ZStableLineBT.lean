import R5ZStableLineBTExec
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZStableLineBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT
open R5ZStableInflate (BTree BPacket RootTop)
open R5ZStableCrownBT
open R5TriProbe (L)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
open R5ZStableScanY (unitTree one)

variable {d J : Forest} {ts : List BTree}

/-- 在真实稳定且叶名有限的入口，按 C++ 顺序先解头，再三遍，最后读包。 -/
def ReadHead (d : Forest) (ts : List BTree) : Prop :=
  RealHead d ∧ stable d = true ∧ FiniteLeaves d ∧
  ∃ J, Inflate (decodeHead d) J ∧ ReadBT J ts

def BackHead (ts : List BTree) (d : Forest) : Prop :=
  ∃ J E, WriteBT ts J ∧ Deflate J E ∧ encodeHead E = d

theorem read_iff (k : ℕ) : ReadHead (head k) ts ↔ ts = [unitTree Tree.empty one k] := by
  constructor
  · rintro ⟨_,_,_,J,i,r⟩
    rw [(inflate_iff k J).mp i] at r;exact (read_packet k).mp r
  intro h;exact ⟨real k,stable_head k,finite k,_,(inflate_iff k _).mpr rfl,(read_packet k).mpr h⟩

theorem back_iff (k : ℕ) : BackHead [unitTree Tree.empty one k] d ↔ d = head k := by
  constructor
  · rintro ⟨J,E,w,t,rfl⟩
    rw [(write_packet k).mp w] at t;rw [(deflate_iff k E).mp t]
  rintro rfl;exact ⟨_,_,(write_packet k).mpr rfl,(passes k).2,rfl⟩

theorem read_source (r : ReadBT J ts) : ∃ k, J = L k := by
  obtain ⟨H,_,_,e,_,_,_,_,t,_⟩ := r
  exact ⟨_,e.trans (congrArg (fun H => forest [[],[(0,H)]]) (scan_spec t))⟩

theorem write_source (w : WriteBT ts J) : ∃ k, ts = trees k := by
  obtain ⟨xs,_,_,_,e,_,m,_⟩ := w
  refine ⟨xs.length,?_⟩
  have p : xs = List.replicate xs.length (R5ZStableScanY.plain Tree.empty) :=
    List.eq_replicate_iff.mpr ⟨rfl,m⟩
  exact e.trans (congrArg (fun ys => [R5ZTipStruct.Tree.mk (.odd 0 [(0,.mk ys one)] []) (.mk [] Tree.empty)]) p)

/-- 无参数的成功图等价。排除其它稳定实头在最高档变成同一读包输入。 -/
theorem read_spec : read d = some ts ↔ ReadHead d ts := by
  rw [read_range]
  constructor
  · rintro ⟨k,rfl,rfl⟩;exact (read_iff k).mpr rfl
  rintro ⟨u,h,f,J,i,r⟩
  obtain ⟨k,rfl⟩ := read_source r
  have e := undo_unique (root_back u h f i.1).1 (passes k).2.2
  have z := (original_run u.1 (stable_iff.mp h).2.2.2).2.2.1
  rw [e] at z;exact ⟨k,z.symm,(read_packet k).mp r⟩

theorem write_spec : write ts = some d ↔ BackHead ts d := by
  rw [write_range]
  constructor
  · rintro ⟨k,rfl,rfl⟩;exact (back_iff k).mpr rfl
  intro a
  obtain ⟨J,E,w,h⟩ := a
  obtain ⟨k,rfl⟩ := write_source w
  exact ⟨k,(back_iff k).mp ⟨J,E,w,h⟩,rfl⟩

theorem inverse : ReadHead d ts ↔ BackHead ts d := by
  rw [← read_spec,← write_spec,read_range,write_range]

theorem roundtrip (k : ℕ) :
    RealHead (encodeHead (L k)) ∧ stable (encodeHead (L k)) = true ∧ FiniteLeaves (encodeHead (L k)) ∧
    decodeHead (encodeHead (L k)) = L k ∧ Inflate (L k) (L k) ∧ Deflate (L k) (L k) ∧
    ReadBT (L k) [unitTree Tree.empty one k] ∧ WriteBT [unitTree Tree.empty one k] (L k) ∧
    read (encodeHead (L k)) = some [unitTree Tree.empty one k] ∧
    write [unitTree Tree.empty one k] = some (encodeHead (L k)) :=
  ⟨real k,stable_head k,finite k,decoded k,(passes k).1,(passes k).2,
    (read_packet k).mpr rfl,(write_packet k).mpr rfl,read_head k,write_trees k⟩

end R5ZStableLineBT
