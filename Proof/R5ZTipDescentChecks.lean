import R5ZTipDescentGap
import R5ZTipDescentReads
import R5ZTipDescentFresh
import R5ZTipDescentPrefix

namespace R5ZTipDescent.Gap
open R5ZTipDepth R5ZTipStruct R5ZHeadWF R5Z.Cantor.Queries
open R5ZTipCompress.YSide (frame)
open R5Z.Cantor.Codec (words)
open R5Z.Cantor.Weak (Word)
open R5ZStableScanY (two paid_head sample test_head)
set_option maxRecDepth 22000
set_option maxHeartbeats 5200000

def zone : List (Packet Word) := [.mk [.mk .dual (.mk [] [])] []]

def push := (sourceY port).compressTip 0 two (frame.body u) zone
def pop := (sourceY port).expandTip 0 two uc [.dual]

theorem empty : tails (sourceY port).leaves zone = [] := by
    simp only [zone,tails,List.flatMap_singleton,Packet.walk,List.map_cons,List.map_nil,
      List.flatten_cons,List.flatten_nil,Tree.walk,List.nil_append,List.append_nil]
    rfl

theorem one : Packed (sourceY port) 0 two (frame.body u) zone uc [.dual] := by
  have l : (sourceY port).headLeaves uc = [0] := by decide +kernel
  refine ⟨?_,?_,?_,List.nodup_singleton _,?_,?_⟩
  · have j : (match push with | some (x,[.dual]) => decide (x = uc) | _ => false) = true := by
      decide +kernel
    change push = _
    split at j <;> first | contradiction | (rw [← of_decide_eq_true j];assumption)
  · have j : (match pop with
        | some (x,[.mk [.mk .dual (.mk [] [])] []]) => decide (x = frame.body u)
        | _ => false) = true := by decide +kernel
    change pop = some (frame.body u,[.mk [.mk .dual (.mk [] [])] []])
    split at j <;> first | contradiction | (rw [← of_decide_eq_true j];assumption)
  · intro t
    simp [zone,collect,Packet.walk,Tree.walk]
  · simp [empty]
  intro i _
  simp [l]

theorem next_slot : yFace.rename (change yFace (reserve 0 Nat.succ)) uc = some u ∧
    yFace.dense uc = yFace.dense u ∧ (uc < [4,10,15] ↔ u < [4,10,15]) ∧
    (∀ i, words.tag i ∈ yFace.q.support u ↔ i = 1) := by
  obtain ⟨_,p,r,_⟩ := dense Heads.weak_model wellY finite.2
  obtain rfl := Option.some.inj (p.symm.trans order.2.1)
  have w : yFace.c.width (yFace.q.support [4,10,15]) = some 0 := by decide +kernel
  have e : yFace.rename (change yFace (reserve 0 Nat.succ)) uc = some u := by decide +kernel
  obtain ⟨y,g,_,j,l,z⟩ := reserved Heads.weak_model (strictMono_nat_of_lt_succ (fun _ => by omega))
    paid_head.1 w r one rfl (f:=Nat.succ)
  obtain rfl := Option.some.inj (g.symm.trans e)
  refine ⟨e,l.symm,j,?_⟩
  intro i
  change yFace.c.tag i ∈ _ ↔ _
  rw [z]
  simp [empty,eq_comm]

open BTBMS (Forest)
open LiftRun (yRun bRun)

def scanPort : Port Word := {port with read := R5ZStableScanY.read}

theorem physical (q : Port Forest) : Solved yRun bRun (forward scanPort q) yFace.Fin ∧
    inner (forward scanPort q) sample = [[4]] ∧ yFace.Fin sample ∧ yRun.stable sample = true := by
  refine ⟨ScanY.solved port q,?_,test_head⟩
  rw [inner,show (forward scanPort q).read sample = _ from R5ZStableScanY.actual]
  rfl
end R5ZTipDescent.Gap
