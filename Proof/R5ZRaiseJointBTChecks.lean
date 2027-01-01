import R5ZRaiseJointBT
import R5ZRaiseImageBTTest
set_option maxHeartbeats 4200000
namespace R5ZRaiseJointBT.Checks
open BTBMS R5ZFan R5ZSupportBT R5ZRaisedBT R5ZRaiseImageBT
open R5ZZoneBTRun hiding first cut
open R5ZTreeBT (book)
open R5ZRaisedBT.Test (first innerKid target staysHigh)
open R5ZRaiseDescBT.Example (spare lastFix)
open R5Z.Cantor.Codec (forests)

/-- 两个单头都写成同一字，旧名占据合册第零位，高名移到第一位。 -/
theorem gap : (book innerKid).high = [first] ∧ (book spare).old = [forests.tag 1] ∧
    reindex (book innerKid) (unite (book innerKid) (book spare)) 0 = some 1 ∧
    reindex (book spare) (unite (book innerKid) (book spare)) 0 = some 0 := by decide +kernel

#guard encode innerKid == some [target]
#guard encode spare == some [target]
#guard together (book innerKid) (book spare) [target] [target] == some ([spare],[target])
#guard (joint innerKid spare).map (fun t => (scanLetters t.1,scanLetters t.2)) == some ([spare],[target])
#guard together (book first) (book innerKid) [] [target] == some ([],[target])
#guard (book (.node [doubleRoot,twice 1,pair 2,pair 2])).high == [first]
#guard (unite (book innerKid) (book (.node [doubleRoot,twice 1,pair 2,pair 2]))).high == [first]
#guard 1 < cut (joinLetters [lastFix])
#guard doubles (joinLetters [lastFix]) == [lastFix]
#guard scanLetters (joinLetters [lastFix]) == [lastFix]
#guard encode staysHigh == some [staysHigh]
#guard decide (target < staysHigh)
#guard admitWord [lastFix]
#guard encode (rebuildHead (joinLetters [lastFix])) == some [lastFix]
#guard (joint (rebuildHead (joinLetters [lastFix])) spare).map (fun t => (scanLetters t.1,scanLetters t.2)) ==
  together (book (rebuildHead (joinLetters [lastFix]))) (book spare) [lastFix] [target]
#guard admitWord [target]
#guard R5ZBTZone.atoms (dropBase (joinLetters [target])) == [forests.tag 0]
#guard isHead staysHigh

/-- 同一候选词把高名改成更大的实头，严界失败。 -/
theorem rejected : ¬ Direct ⟨[staysHigh],[]⟩ [target] := by
  intro f
  obtain ⟨_,_,_,g,j,k,l⟩ := f staysHigh (.head _)
  obtain ⟨_,y,h,_,rfl⟩ := encode_iff.mp g
  have v : R5ZTreeBT.raiseHead staysHigh = some (joinLetters [staysHigh]) := by decide +kernel
  obtain rfl := Option.some.inj (h.symm.trans v)
  rw [show scanLetters (joinLetters [staysHigh]) = [staysHigh] by decide +kernel] at j
  have p : remap (book staysHigh) (unite (book staysHigh) ⟨[staysHigh],[]⟩) [staysHigh] = some [staysHigh] := by decide +kernel
  have q : remap ⟨[staysHigh],[]⟩ (unite (book staysHigh) ⟨[staysHigh],[]⟩) [target] = some [target] := by decide +kernel
  obtain rfl := Option.some.inj (j.symm.trans p)
  obtain rfl := Option.some.inj (k.symm.trans q)
  exact (show [target] < [staysHigh] by decide +kernel).not_gt l

theorem no_decode : ¬ ∃ n d, decode n ⟨[staysHigh],[]⟩ [target] = some d :=
  fun g => rejected ((decode_direct_iff _ _).mp g).2
end R5ZRaiseJointBT.Checks
