import R5ZFullBTPairExec
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFullBTPair
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT
open R5ZStableInflate (BTree BPacket RootTop)
open R5ZStableCrownBT
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)

variable {d : Forest} {ts : List BTree}

def ReadHead (d : Forest) (ts : List BTree) : Prop :=
  RealHead d ∧ stable d = true ∧ FiniteLeaves d ∧ ∃ J, Inflate (decodeHead d) J ∧ ReadBT J ts

def BackHead (ts : List BTree) (d : Forest) : Prop :=
  ∃ J E, WriteBT ts J ∧ Deflate J E ∧ encodeHead E = d

theorem read_iff (k : ℕ) (p : Bool) : ReadHead (head k p) ts ↔ ts = trees k p := by
  constructor
  · rintro ⟨_,_,_,J,h,r⟩
    rw [(inflate_iff k p J).mp h] at r;exact (read_packet k p).mp r
  rintro rfl;exact ⟨real k p,stable_head k p,finite k p,_,(inflate_iff k p _).mpr rfl,packet_read k p⟩

theorem back_iff (k : ℕ) (p : Bool) : BackHead (trees k p) d ↔ d = head k p := by
  constructor
  · rintro ⟨J,E,w,t,rfl⟩
    rw [(write_packet k p).mp w] at t;rw [(deflate_iff k p E).mp t]
  rintro rfl;exact ⟨_,_,packet_write k p,(passes k p).2,rfl⟩

theorem head_range : ReadHead d ts ↔ ∃ k p, d = head k p ∧ ts = trees k p := by
  constructor
  · rintro ⟨u,h,f,J,i,r⟩
    obtain ⟨k,p,rfl,rfl⟩ := read_range.mp r
    have e := undo_unique (root_back u h f i.1).1 (undo k p)
    have z := (original_run u.1 (stable_iff.mp h).2.2.2).2.2.1
    rw [e] at z;exact ⟨k,p,z.symm,rfl⟩
  rintro ⟨k,p,rfl,rfl⟩;exact (read_iff k p).mpr rfl

theorem inverse : ReadHead d ts ↔ BackHead ts d := by
  rw [head_range]
  constructor
  · rintro ⟨k,p,rfl,rfl⟩;exact (back_iff k p).mpr rfl
  rintro ⟨J,E,w,a,rfl⟩
  obtain ⟨k,p,rfl,rfl⟩ := write_range.mp w
  exact ⟨k,p,(back_iff k p).mp ⟨_,_,w,a,rfl⟩,rfl⟩

theorem read_spec : read d = some ts ↔ ReadHead d ts := by
  rw [head_range]
  constructor
  · unfold read;dsimp only;split
    · next e =>
      intro h;obtain ⟨J,t,r⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k,p,x⟩,i⟩ := inflate_spec.mp t
      rw [x] at i e
      rw [←decoded] at i
      rw [(inflate_iff k p J).mp i] at r
      exact ⟨k,p,e.symm,(read_packet k p).mp (readBT_spec.mp r)⟩
    intro h;contradiction
  rintro ⟨k,p,rfl,rfl⟩;exact read_head k p

theorem write_spec : write ts = some d ↔ BackHead ts d := by
  constructor
  · intro h;obtain ⟨E,t,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨J,a,b⟩ := Option.bind_eq_some_iff.mp t
    exact ⟨_,_,writeBT_spec.mp a,(deflate_spec.mp b).2,rfl⟩
  rw [←inverse,head_range]
  rintro ⟨k,p,rfl,rfl⟩;exact write_trees k p

theorem roundtrip (k : ℕ) (p : Bool) :
    RealHead (head k p) ∧ stable (head k p) = true ∧ FiniteLeaves (head k p) ∧
    (read (head k p)).bind write = some (head k p) ∧ (write (trees k p)).bind read = some (trees k p) := by
  rw [read_head,write_trees,Option.bind_some,Option.bind_some]
  exact ⟨real k p,stable_head k p,finite k p,write_trees k p,read_head k p⟩
end R5ZFullBTPair
