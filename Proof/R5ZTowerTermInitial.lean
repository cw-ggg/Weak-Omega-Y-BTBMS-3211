import R5ZFullTerm
import R5ZCantorLiftTowerSeed

namespace R5ZTowerTerm
open R5ZTipDescent R5ZTipDepth R5ZHeadWF R5Z.Cantor.Queries
open LiftRun (yRun bRun)
open LiftRun.Tower (yPort bPort)
open R5Z.Cantor.Weak (Word)
open BTBMS (Forest)
open R5ZFullReadY (tower forestB batchFee tower_succ)
open R5ZStableScanY (one)
open R5ZFullTowerPacket (readBT read_range readBT_spec)
open R5ZStableInflate (BTree)
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

abbrev YMachine := forward yPort bPort
abbrev BMachine := backward bPort yPort

/-- 对任意扫描深度，价包只含空尾的 dual，奇头的高孩子仍为一座塔。 -/
theorem tower_free {m : ℕ} (n k i : ℕ) :
    ∀ t ∈ tower (.empty : Forest) one n k i, TreeOK BMachine.src m (fun _ => False) t := by
  induction k generalizing i with
  | zero => exact List.forall_mem_nil _
  | succ k ih =>
    rw [tower_succ]
    refine List.forall_mem_singleton.mpr (tree (odd ?_ (ih (i+1))) bare)
    intro p j
    unfold batchFee at j
    rcases List.mem_append.mp j with r | r
    · rw [(List.mem_replicate.mp r).2]; exact packet (List.forall_mem_singleton.mpr dual)
    rw [List.mem_singleton.mp r]
    by_cases h : i+1 < n
    · rw [if_pos h]; exact packet (List.forall_mem_singleton.mpr dual)
    rw [if_neg h]; exact bare

theorem readB {c : Forest} {ts : List BTree} {m : ℕ} (e : BMachine.read c = some ts) :
    ∀ t ∈ ts, TreeOK BMachine.src m (fun _ => False) t := by
  change ((R5ZFullTowerBT.inflateHead c).bind readBT <|> LiftRun.Full.bPort.read c) = some ts at e
  cases a : (R5ZFullTowerBT.inflateHead c).bind readBT with
  | none => rw [a] at e; exact R5ZFullTerm.readB e
  | some us =>
    rw [a] at e
    change some us = some ts at e
    cases e
    obtain ⟨_,_,u⟩ := Option.bind_eq_some_iff.mp a
    obtain ⟨k,_,rfl⟩ := read_range.mp (readBT_spec.mp u)
    exact tower_free _ _ _

theorem callsY {c z : Word} (i : z ∈ inner YMachine c) : z = [4] := by
  rw [inner] at i
  split at i
  · contradiction
  next ts e =>
    obtain ⟨t,j,h⟩ := List.mem_flatMap.mp i
    exact R5ZFullTerm.readY e t j _ _ h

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

theorem initialB : Initial bRun bFace BMachine := fun _ _ _ _ i => (callsB i).elim

theorem solvedY : Solved yRun bRun YMachine yFace.Fin := R5ZTipDescent.solvedY initialY
theorem solvedB : Solved bRun yRun BMachine bFace.Fin := R5ZTipDescent.solvedB initialB
end R5ZTowerTerm
