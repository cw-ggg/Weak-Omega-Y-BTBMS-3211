import R5ZCantorLiftSelfRun
import R5ZTowerTerm

namespace R5ZSelfTerm
open R5ZTipDescent R5ZTipDepth R5ZHeadWF R5Z.Cantor.Queries
open LiftRun (yRun bRun)
open LiftRun.Self (yPort bPort)
open R5Z.Cantor.Weak (Word)
open BTBMS (Forest)
open R5ZStableScanY (YTree YPacket empty)
open R5ZStableInflate (BTree BPacket)
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

abbrev YMachine := forward yPort bPort
abbrev BMachine := backward bPort yPort

namespace WeakRead
open R5ZFullTerm.WeakRead (Good charge fees)
open R5ZFullReadY (Book)
open R5ZSelfReadY (node charges readBook)
variable {m : ℕ} {b : Book} {i z n : ℕ} {path : List ℕ}

theorem child {below : ℕ → List ℕ → Option YPacket} {t : YTree}
    (g : ∀ i path p, below i path = some p → Good m p)
    (e : node b i path below = some t) : TreeOK YMachine.src m (· = [4]) t := by
  simp only [node,charges,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,
    Option.some.injEq] at e
  obtain ⟨_,_,_,⟨_,_,a⟩,_,_,_,r,rfl⟩ := e
  exact charge (fees a) (g _ _ _ r)

theorem descend {v : YPacket} (e : R5ZSelfReadY.packet b z n i path = some v) : Good m v := by
  induction n generalizing i path v with
  | zero =>
    change (if i = z then some empty else none) = some v at e
    split at e
    · cases e; simp [Good, empty]
    contradiction
  | succ n ih =>
    change (if i = z then some empty else (node b i path (R5ZSelfReadY.packet b z n)).bind
      fun t => some (.mk [t] [])) = some v at e
    split at e
    · cases e; simp [Good, empty]
    obtain ⟨t,a,k⟩ := Option.bind_eq_some_iff.mp e
    cases k
    exact List.forall_mem_singleton.mpr (child (fun _ _ _ r => ih r) a)

theorem read {w : Word} {ts : List YTree} (e : R5ZSelfReadY.read w = some ts) :
    ∀ t ∈ ts, TreeOK YMachine.src m (· = [4]) t := by
  simp only [R5ZSelfReadY.read,readBook,Option.bind_eq_bind,Option.pure_def,
    Option.bind_eq_some_iff] at e
  obtain ⟨_,_,⟨us,v⟩,a,r⟩ := e
  obtain ⟨_,_,k⟩ := Option.bind_eq_some_iff.mp r
  cases k
  exact descend a
end WeakRead

namespace OrdinaryRead
open R5ZSelfPacketBT (Reads readBT readBT_spec)
open R5ZFullTowerPacket (unpack)
variable {m z u : ℕ} {path : List ℕ} {ts : List BTree}

theorem fee {e : ℕ × Forest} {f : ℕ × BPacket} (h : unpack z path e = some f) :
    PacketOK BMachine.src m (fun _ => False) f.2 := by
  simp only [unpack,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,h⟩ := h
  split at h
  · cases h; exact repeated
  split at h
  · cases h; exact repeated
  contradiction

/-- 不假设单支。高孩子、低续接及其余兄弟均受同一归纳不变量约束。 -/
theorem descend {r : R5Z.PhysBT.Stack} (a : Reads z u path r ts) :
    ∀ t ∈ ts, TreeOK BMachine.src m (fun _ => False) t := by
  induction a with
  | nil => exact List.forall_mem_nil _
  | @node z u p j path c y T B S r ks us _ _ _ _ pay _ _ _ _ _ down rest =>
    obtain ⟨h,l,eq,cut,_⟩ := R5ZStableScanY.split_spec j r ks (.empty : Forest)
    rw [eq]
    refine List.forall_mem_cons.mpr ⟨tree (odd ?_ ?_) (packet ?_),rest⟩
    · intro f i
      obtain ⟨_,_,e⟩ := R5Z.Cantor.Table.memberRight (R5Z.Cantor.Table.map_iff.mp pay) i
      exact fee e
    · intro t i; apply down; rw [←cut]; exact List.mem_append_left _ i
    intro t i; apply down; rw [←cut]; exact List.mem_append_right _ i

theorem read {x : Forest} (e : readBT x = some ts) :
    ∀ t ∈ ts, TreeOK BMachine.src m (fun _ => False) t := by
  obtain ⟨_,_,h,_⟩ := readBT_spec.mp e
  exact descend h
end OrdinaryRead

theorem readY {c : Word} {ts : List YTree} {m : ℕ} (e : YMachine.read c = some ts) :
    ∀ t ∈ ts, TreeOK YMachine.src m (· = [4]) t := by
  change (LiftRun.Tower.yPort.read c <|> R5ZSelfReadY.read c) = some ts at e
  cases a : LiftRun.Tower.yPort.read c with
  | none => rw [a] at e; exact WeakRead.read e
  | some us => rw [a] at e; exact R5ZFullTerm.readY (a.trans e)

theorem readB {c : Forest} {ts : List BTree} {m : ℕ} (e : BMachine.read c = some ts) :
    ∀ t ∈ ts, TreeOK BMachine.src m (fun _ => False) t := by
  change (LiftRun.Tower.bPort.read c <|> (R5ZSelfPassBT.inflateHead c).bind R5ZSelfPacketBT.readBT) = some ts at e
  cases a : LiftRun.Tower.bPort.read c with
  | none =>
    rw [a] at e
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp e
    exact OrdinaryRead.read h
  | some us => rw [a] at e; exact R5ZTowerTerm.readB (a.trans e)

theorem callsY {c z : Word} (i : z ∈ inner YMachine c) : z = [4] := by
  rw [inner] at i
  split at i
  · contradiction
  next ts e =>
    obtain ⟨t,j,h⟩ := List.mem_flatMap.mp i
    exact readY e t j _ _ h

theorem callsB {c z : Forest} (i : z ∈ inner BMachine c) : False := by
  rw [inner] at i
  split at i
  · contradiction
  next ts e =>
    obtain ⟨t,j,h⟩ := List.mem_flatMap.mp i
    exact readB e t j _ _ h

theorem entryY {c : Word} (f : yFace.real c) (s : yRun.stable c = true) :
    Entry yFace YMachine c := by
  intro z i
  rw [callsY i]
  refine ⟨R5ZStableScanY.small_head,?_⟩
  obtain ⟨v,rfl,_⟩ := f.2
  obtain ⟨ne,_,_⟩ := R5ZStableY.stable_iff.mp s
  cases v with
  | nil => contradiction
  | cons => exact List.Lex.cons List.Lex.nil

theorem entryB (c : Forest) : Entry bFace BMachine c := fun _ i => (callsB i).elim

theorem initialY : Initial yRun yFace YMachine := fun _ f s => entryY f.1 s
theorem initialB : Initial bRun bFace BMachine := fun c _ _ => entryB c

theorem innerY (c : Word) : inner YMachine c = List.replicate (inner YMachine c).length [4] :=
  List.eq_replicate_iff.mpr ⟨rfl,fun _ i => callsY i⟩

theorem innerB (c : Forest) : inner BMachine c = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ i => callsB i

theorem returnsB (c : Forest) : returns bRun BMachine c = [] := by
  rw [returns,innerB];rfl

theorem returnsY (c : Word) : returns yRun YMachine c = [] := by
  unfold returns
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z i
  obtain ⟨t,j,h⟩ := List.mem_flatMap.mp i
  rw [callsY j] at h
  contradiction

theorem solvedY : Solved yRun bRun YMachine yFace.Fin := R5ZTipDescent.solvedY initialY
theorem solvedB : Solved bRun yRun BMachine bFace.Fin := R5ZTipDescent.solvedB initialB

open R5ZTipStruct (Tree forest)

/-- 换树成功时的实际日志。即使后续写出失败，此结论仍成立。 -/
theorem logY {c : Word} {ts : List YTree} {m k n : ℕ} {small : Word → Option Forest}
    {log : List (Word × Forest)} {out : List BTree} (r : YMachine.read c = some ts)
    (a : forest YMachine.src YMachine.dst ⟨small,run yRun bRun YMachine n⟩ m k ts = some (log,out)) :
    log = List.replicate log.length ([4],R5ZRenameBT.least) := by
  let f := run yRun bRun YMachine n
  obtain ⟨eq,v⟩ := (trace YMachine.src YMachine.dst small f f m k ts).log _ _ a
  refine List.eq_replicate_iff.mpr ⟨rfl,?_⟩
  rintro ⟨x,y⟩ i
  have p := v _ i
  have h : x ∈ log.map Prod.fst := List.mem_map.mpr ⟨_,i,rfl⟩
  rw [eq] at h
  obtain ⟨t,j,l⟩ := List.mem_flatMap.mp h
  obtain rfl := readY (m:=m) r t j k x l
  have b : run yRun bRun YMachine 1 [4] = some R5ZRenameBT.least := rfl
  have e : y = R5ZRenameBT.least := Option.some.inj ((graph.mp p).2.symm.trans (graph.mp b).2)
  rw [e]

theorem logB {c : Forest} {ts : List BTree} {m k : ℕ} {small f : Forest → Option Word}
    {log : List (Forest × Word)} {out : List YTree} (r : BMachine.read c = some ts)
    (a : forest BMachine.src BMachine.dst ⟨small,f⟩ m k ts = some (log,out)) : log = [] := by
  obtain ⟨eq,_⟩ := (trace BMachine.src BMachine.dst small f f m k ts).log _ _ a
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p i
  have h : p.1 ∈ log.map Prod.fst := List.mem_map.mpr ⟨_,i,rfl⟩
  rw [eq] at h
  obtain ⟨t,j,l⟩ := List.mem_flatMap.mp h
  exact readB (m:=m) r t j k _ l
end R5ZSelfTerm
