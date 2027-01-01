import R5ZSelfPacketBTRead
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZSelfPacketBT
open BTBMS R5Z R5Z.HistStart.Bare
open R5Z.PhysBT (forest Stack)
open R5ZStableInflate (BPacket BTree Charges)
open R5ZStableScanY (plain one charged grade)
open R5ZFullTowerPacket (unpack pack push StackRun stack_eval)
open R5ZStableCrownBT (Pad Prune)

def ReadBT (J : Forest) (ts : List BTree) : Prop :=
  ∃ t, J = forest ([]::t) ∧ Reads 1 0 [0] t ts ∧ ∀ a ∈ ts, grade a = 1

def WriteBT (ts : List BTree) (J : Forest) : Prop :=
  ∃ t, J = forest ([]::t) ∧ Writes 1 0 [0] ts t

def readBT (J : Forest) : Option (List BTree) := do
  let []::t := J.cols | none
  let ts ← scan t.length 1 0 [0] t
  guard (ts.all fun a => grade a == 1)
  return ts

def writeBT (fuel : ℕ) (ts : List BTree) : Option Forest :=
  (put fuel 1 0 [0] ts).map (fun t => forest ([]::t))

variable {J K : Forest} {ts us : List BTree} {fuel : ℕ}

theorem readBT_spec : readBT J = some ts ↔ ReadBT J ts := by
  constructor
  · obtain ⟨(_|⟨(_|_),t⟩)⟩ := J <;> try exact fun h => by contradiction
    intro h
    simp only [readBT,Tree.cols,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,
      Option.pure_def,Option.some.injEq] at h
    obtain ⟨s,g,_,b,rfl⟩ := h
    exact ⟨t,rfl,scan_sound g,fun a m => beq_iff_eq.mp (List.all_eq_true.mp b a m)⟩
  rintro ⟨t,rfl,r,g⟩
  have q : (ts.all fun a => grade a == 1) = true :=
    List.all_eq_true.mpr fun x m => beq_iff_eq.mpr (g x m)
  simp only [readBT,Tree.cols,guard,r.run le_rfl,Option.bind_eq_bind,Option.bind_some,q,
    if_true,Option.pure_def]

theorem writeBT_spec : writeBT fuel ts = some J ↔ WriteBT ts J ∧ J.cols.tail.length ≤ fuel := by
  rw [writeBT,Option.map_eq_some_iff]
  constructor
  · rintro ⟨t,h,rfl⟩;exact ⟨⟨t,rfl,(put_sound h).1⟩,(put_sound h).2⟩
  rintro ⟨⟨t,rfl,r⟩,b⟩;exact ⟨t,r.run b,rfl⟩

theorem ReadBT.unique (a : ReadBT J ts) (b : ReadBT J us) : ts = us :=
  Option.some.inj ((readBT_spec.mpr a).symm.trans (readBT_spec.mpr b))

theorem WriteBT.unique (a : WriteBT ts J) (b : WriteBT ts K) : J = K := by
  obtain ⟨t,rfl,w⟩ := a
  obtain ⟨u,rfl,h⟩ := b
  rw [w.unique h]

theorem ReadBT.write (a : ReadBT J ts) : WriteBT ts J := by
  obtain ⟨t,rfl,r,_⟩ := a;exact ⟨t,rfl,r.write⟩

theorem read_write (a : ReadBT J ts) : WriteBT ts K ↔ K = J := by
  refine ⟨fun b => b.unique a.write,?_⟩
  rintro rfl;exact a.write

theorem inverse (img : ∃ K, ReadBT K ts) :
    writeBT fuel ts = some J ↔ readBT J = some ts ∧ J.cols.tail.length ≤ fuel := by
  rw [writeBT_spec,readBT_spec]
  obtain ⟨K,h⟩ := img
  exact and_congr ⟨fun w => (read_write h |>.mp w).symm ▸ h,ReadBT.write⟩ Iff.rfl

theorem read_table : readBT table = some trees := by rfl

theorem packet_read : ReadBT table trees := readBT_spec.mp read_table

theorem read_packet : ReadBT table ts ↔ ts = trees := by
  refine ⟨fun b => b.unique packet_read,?_⟩
  rintro rfl;exact packet_read

theorem write_packet : WriteBT trees J ↔ J = table := read_write packet_read

theorem write_trees (b : 4 ≤ fuel) : writeBT fuel trees = some table :=
  writeBT_spec.mpr ⟨packet_read.write,b⟩

theorem actual : (∀ ts, ReadBT table ts ↔ ts = trees) ∧ (∀ J, WriteBT trees J ↔ J = table) ∧
    readBT table = some trees ∧ (∀ f J, writeBT f trees = some J ↔ J = table ∧ 4 ≤ f) := by
  refine ⟨fun _ => read_packet,fun _ => write_packet,read_table,?_⟩
  intro f J;rw [writeBT_spec,write_packet]
  constructor <;> rintro ⟨rfl,b⟩ <;> exact ⟨rfl,b⟩

theorem roundtrip : (readBT table).bind (writeBT 4) = some table ∧
    (writeBT 4 trees).bind readBT = some trees := by
  rw [read_table,write_trees le_rfl,Option.bind_some,Option.bind_some,write_trees le_rfl,read_table]
  exact ⟨rfl,rfl⟩

end R5ZSelfPacketBT
