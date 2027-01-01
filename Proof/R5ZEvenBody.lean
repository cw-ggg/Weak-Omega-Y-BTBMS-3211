import R5ZEvenBodyPacket
import R5ZEvenBodyPhysical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
namespace R5ZEvenBody
open BTBMS R5Z.PhysBT R5ZStableBT R5ZStableCrownBT
open R5ZEvenBT (inflate deflate)
open R5ZStableInflate (BTree)
open R5ZRenameBT (FiniteLeaves)
open R5ZZoneBTRun (RealHead)

variable {d : Forest} {ts : List BTree}

def read (d : Forest) : Option (List BTree) :=
  let E := decodeHead d
  if stable d = true ∧ encodeHead E = d then (inflate E).bind readBT else none

def write (ts : List BTree) : Option Forest :=
  ((writeBT ts).bind deflate).map encodeHead

theorem read_head (n : ℕ) : read (head n) = some (trees n) := by
  rw [read,decoded,if_pos ⟨stable_head n,rfl⟩,forward,Option.bind_some,read_table]

theorem write_head (n : ℕ) : write (trees n) = some (head n) := by
  rw [write,write_trees,Option.bind_some,backward];rfl

theorem read_range : read d = some ts ↔ ∃ n, d = head n ∧ ts = trees n := by
  constructor
  · unfold read;dsimp only
    split
    · next g =>
      intro h
      obtain ⟨J,i,p⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨n,rfl,rfl⟩ := read_packet.mp p
      unfold inflate at i
      split at i
      · exact ⟨n,g.2.symm.trans (congrArg encodeHead (Option.some.inj i)),rfl⟩
      contradiction
    intro h;contradiction
  rintro ⟨n,rfl,rfl⟩;exact read_head n

theorem write_range : write ts = some d ↔ ∃ n, d = head n ∧ ts = trees n := by
  constructor
  · intro h
    obtain ⟨E,f,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨J,w,g⟩ := Option.bind_eq_some_iff.mp f
    obtain ⟨n,rfl,rfl⟩ := write_packet.mp w
    rw [backward] at g;cases g;exact ⟨n,rfl,rfl⟩
  rintro ⟨n,rfl,rfl⟩;exact write_head n

def ReadHead (d : Forest) (ts : List BTree) : Prop :=
  RealHead d ∧ stable d = true ∧ FiniteLeaves d ∧
  ∃ J, Inflate (decodeHead d) J ∧ readBT J = some ts

def BackHead (ts : List BTree) (d : Forest) : Prop :=
  ∃ J E, writeBT ts = some J ∧ Deflate J E ∧ encodeHead E = d

theorem read_spec : read d = some ts ↔ ReadHead d ts := by
  rw [read_range]
  constructor
  · rintro ⟨n,rfl,rfl⟩
    exact ⟨real n,stable_head n,finite n,_,(inflate_iff n _).mpr rfl,read_table n⟩
  rintro ⟨u,h,f,J,i,r⟩
  obtain ⟨n,rfl,rfl⟩ := read_packet.mp r
  have e := undo_unique (root_back u h f i.1).1 (passes n).2.2.2.2.2
  have z := (original_run u.1 (stable_iff.mp h).2.2.2).2.2.1
  rw [e] at z;exact ⟨n,z.symm,rfl⟩

theorem write_spec : write ts = some d ↔ BackHead ts d := by
  rw [write_range]
  constructor
  · rintro ⟨n,rfl,rfl⟩
    exact ⟨_,_,write_trees n,(passes n).2,rfl⟩
  rintro ⟨J,E,w,t,rfl⟩
  obtain ⟨n,rfl,rfl⟩ := write_packet.mp w
  rw [(deflate_iff n E).mp t];exact ⟨n,rfl,rfl⟩

theorem inverse : read d = some ts ↔ write ts = some d := by rw [read_range,write_range]

theorem roundtrip (n : ℕ) :
    IsStd (table n) ∧ table n < R5WReselectReview.point.val ∧
    RealHead (head n) ∧ stable (head n) = true ∧ FiniteLeaves (head n) ∧
    ReadHead (head n) (trees n) ∧ BackHead (trees n) (head n) :=
  ⟨standard n,below n,real n,stable_head n,finite n,read_spec.mp (read_head n),write_spec.mp (write_head n)⟩

end R5ZEvenBody
