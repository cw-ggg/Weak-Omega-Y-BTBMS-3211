import R5ZFullTermRead
namespace R5ZFullTerm
open R5ZTipDescent R5ZTipDepth R5ZHeadWF R5Z.Cantor.Queries
open LiftRun (yRun bRun)
open LiftRun.Full (yPort bPort)
open R5Z.Cantor.Weak (Word)
open BTBMS (Forest)
open R5ZStableScanY (YTree)
open R5ZStableInflate (BTree)
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

theorem readY {c : Word} {ts : List YTree} {m : ℕ} (e : YMachine.read c = some ts) :
    ∀ t ∈ ts, TreeOK YMachine.src m (· = [4]) t := by
  change (R5ZStableScanY.read c <|> R5ZFullReadY.read c) = some ts at e
  cases a : R5ZStableScanY.read c with
  | none => rw [a] at e; exact WeakRead.full e
  | some us =>
    rw [a] at e
    change some us = some ts at e
    cases e
    intro t j
    obtain ⟨_,_,b⟩ := R5Z.Cantor.Table.memberRight (R5Z.Cantor.Table.map_iff.mp a) j
    exact ScanY.node (p:=yPort) b rfl

theorem readB {c : Forest} {ts : List BTree} {m : ℕ} (e : BMachine.read c = some ts) :
    ∀ t ∈ ts, TreeOK BMachine.src m (fun _ => False) t := by
  change (R5ZStableLineBT.read c <|> R5ZFullBTPair.read c) = some ts at e
  cases a : R5ZStableLineBT.read c with
  | some us =>
    rw [a] at e
    change some us = some ts at e
    cases e
    obtain ⟨k,_,rfl⟩ := R5ZStableLineBT.read_range.mp a
    exact List.forall_mem_singleton.mpr (tree (odd (List.forall_mem_singleton.mpr repeated)
      (by simp)) bare)
  | none =>
    rw [a] at e
    obtain ⟨k,p,_,rfl⟩ := R5ZFullBTPair.head_range.mp (R5ZFullBTPair.read_spec.mp e)
    refine List.forall_mem_singleton.mpr (tree (odd (List.forall_mem_singleton.mpr repeated)
      (List.forall_mem_singleton.mpr (tree (odd ?_ (by simp)) bare))) bare)
    exact List.forall_mem_cons.mpr ⟨repeated,List.forall_mem_singleton.mpr bare⟩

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

theorem initialY : Initial yRun yFace YMachine := by
  intro c f s z i
  rw [callsY i]
  refine ⟨R5ZStableScanY.small_head,?_⟩
  obtain ⟨v,rfl,_⟩ := f.1.2
  obtain ⟨ne,_,_⟩ := R5ZStableY.stable_iff.mp s
  cases v with
  | nil => contradiction
  | cons => exact List.Lex.cons List.Lex.nil

theorem initialB : Initial bRun bFace BMachine :=
  fun _ _ _ _ i => (callsB i).elim

theorem solvedY : Solved yRun bRun YMachine yFace.Fin := R5ZTipDescent.solvedY initialY
theorem solvedB : Solved bRun yRun BMachine bFace.Fin := R5ZTipDescent.solvedB initialB
end R5ZFullTerm
