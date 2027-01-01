import R5ZCantorLiftEvenFamily

namespace R5ZEvenTerm
open R5ZTipDepth (inner Machine)
open R5ZTipDescent R5ZHeadWF R5Z.Cantor.Queries
open LiftRun (yRun bRun)
open LiftRun.Even (weakMachine ordinaryMachine)
open R5Z.Cantor.Weak (Word)
open BTBMS (Forest)
open R5ZStableScanY (YTree)
open R5ZStableInflate (BTree)
open R5ZRenameBT (least)
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem readY {c : Word} {ts : List YTree} {m : ℕ} (e : weakMachine.read c = some ts) :
    ∀ t ∈ ts, TreeOK weakMachine.src m (· = [4]) t := by
  change (LiftRun.Self.yPort.read c <|> R5ZEvenFamily.readMany c) = some ts at e
  cases a : LiftRun.Self.yPort.read c with
  | none => rw [a] at e; exact R5ZEvenFamily.inner e
  | some us => rw [a] at e; exact R5ZSelfTerm.readY (a.trans e)

/-- 旧端口没有直接内调。新端口每个直接内调都来自实际读到的整族头。 -/
theorem readB {c : Forest} {ts : List BTree} {m : ℕ} (e : ordinaryMachine.read c = some ts) :
    ∀ t ∈ ts, TreeOK ordinaryMachine.src m (fun z => z = least ∧ ∃ k, c = R5ZEvenBT.head k) t := by
  change (LiftRun.Self.bPort.read c <|> R5ZEvenBT.read c) = some ts at e
  cases a : LiftRun.Self.bPort.read c with
  | some us =>
    rw [a] at e
    exact fun t j n z i => (R5ZSelfTerm.readB (m:=m) (a.trans e) t j n z i).elim
  | none =>
    rw [a] at e
    obtain ⟨k,rfl,rfl⟩ := R5ZEvenBT.read_range.mp e
    rw [R5ZEvenBT.trees,List.forall_mem_singleton]
    refine tree (odd (List.forall_mem_singleton.mpr bare) ?_) bare
    intro t i
    rw [(List.mem_replicate.mp i).2]
    exact tree (R5ZTipDescent.even (h:=least) (atoms:=[]) rfl ⟨rfl,k,rfl⟩ (by simp)) bare

theorem direct {X Z : Type} {P : Machine X Z} {c z : X} {B : X → Prop}
    (read : ∀ {ts m}, P.read c = some ts → ∀ t ∈ ts, TreeOK P.src m B t)
    (i : z ∈ inner P c) : B z := by
  rw [inner] at i
  split at i
  · contradiction
  next ts e =>
    obtain ⟨t,j,h⟩ := List.mem_flatMap.mp i
    exact read e t j _ _ h

theorem callsY {c z : Word} (i : z ∈ inner weakMachine c) : z = [4] := direct (B:=fun u => u = [4]) readY i

theorem sourceB {c z : Forest} (i : z ∈ inner ordinaryMachine c) :
    z = least ∧ ∃ k, c = R5ZEvenBT.head k :=
  direct (B:=fun u => u = least ∧ ∃ k, c = R5ZEvenBT.head k) readB i

theorem callsB {c z : Forest} (i : z ∈ inner ordinaryMachine c) : z = least := (sourceB i).1

theorem entryY {c : Word} (v : yFace.real c) (s : yRun.stable c = true) :
    Entry yFace weakMachine c := by
  intro z i
  rw [callsY i]
  refine ⟨R5ZStableScanY.small_head,?_⟩
  obtain ⟨u,rfl,_⟩ := v.2
  obtain ⟨ne,_,_⟩ := R5ZStableY.stable_iff.mp s
  cases u with
  | nil => contradiction
  | cons => exact List.Lex.cons List.Lex.nil

theorem entryB (c : Forest) : Entry bFace ordinaryMachine c := by
  intro z i
  obtain ⟨rfl,k,rfl⟩ := sourceB i
  exact ⟨(R5ZEvenBT.small k).1,(R5ZEvenBT.small k).2.1⟩

theorem initialY : Initial yRun yFace weakMachine := fun _ f s => entryY f.1 s
theorem initialB : Initial bRun bFace ordinaryMachine := fun c _ _ => entryB c
end R5ZEvenTerm
