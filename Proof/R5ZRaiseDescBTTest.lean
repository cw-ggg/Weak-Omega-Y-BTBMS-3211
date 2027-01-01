import R5ZRaiseDescBT
import R5ZRaisedBTTest
set_option maxHeartbeats 1900000
namespace R5ZRaiseDescBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaisedBT
open R5ZTreeBT (head low layer tree packet book raiseHead Blocks)
open R5Z.Cantor (Named)
open R5ZBTMaterial (paintAll)
variable {d e y h : Forest} {cs ds bs : List Column} {c : Column} {p q r i n : ℕ}
  {s t : Forward} {f : ℕ → ℕ} {w : Layer} {b : Book}

namespace Example
open R5ZRaisedBT.Test

def spare : Forest := .node [doubleRoot,[(1,.node [bare 2,twice 3,twice 3])]]
def lastFix : Forest := .node [doubleRoot,[(1,.node [[(2,.empty),(1,.empty)]])]]

#guard encode innerKid == some [target]
#guard encode target == some [target]
#guard (book innerKid).high == [R5ZRaisedBT.Test.first]
#guard (book spare).high == []
#guard encode spare == some [target]
#guard encode lastFix == some [innerKid]

theorem lengths : mu innerKid = 5 ∧ mu target = 6 ∧ size innerKid = 4 ∧ size target = 3 ∧
    size spare = 3 ∧ size lastFix = 4 := by decide +kernel

theorem firstDrops : ¬ Stable innerKid := by
  intro h
  have v := h.2.2.2
  cases v with
  | keep _ a _ =>
    have u : ClearPairs [pair 2] := a _ (.head _)
    cases u with
    | keep k _ _ => contradiction

theorem noFix (cs : List Column) (p q : ℕ) (n : q ≠ 1) :
    ¬ Fix [[(1,.node (cs ++ [[(p,.empty),(q,.empty)]]))]] := by
  intro f
  cases f with
  | atTip h => simp at h
  | inner h l m =>
    obtain rfl := Option.some.inj h
    obtain rfl := congrArg Prod.snd (Option.some.inj l)
    cases m with
    | atTip a => simp [Tree.cols,n] at a
    | inner a g t =>
      change (cs ++ [[(p,Tree.empty),(q,Tree.empty)]]).getLast? = _ at a
      rw [List.getLast?_concat] at a
      obtain rfl := Option.some.inj a
      obtain rfl := congrArg Prod.snd (Option.some.inj g)
      cases t <;> contradiction

theorem terminal : Stable target := by
  refine ⟨by decide,by decide,noFix [bare 2] 3 3 (by decide),.keep rfl ?_ .nil⟩
  intro e m;obtain rfl := List.mem_singleton.mp m
  exact .skip .nil

theorem gapped : Stable spare := by
  refine ⟨by decide,by decide,noFix [bare 2,twice 3] 3 3 (by decide),.keep rfl ?_ .nil⟩
  intro e m;obtain rfl := List.mem_singleton.mp m
  exact .skip .nil

theorem ranks : rank lastFix = 9 ∧ rank innerKid = 8 ∧ rank target = 6 ∧ rank spare = 6 := by
  have u : Fix lastFix.cols.tail := .inner (p:=1) (F:=.node [[(2,.empty),(1,.empty)]])
    (c:=[(1,.node [[(2,.empty),(1,.empty)]])]) rfl rfl (.atTip (p:=2) rfl)
  have v : ¬ Fix innerKid.cols.tail := noFix [] 2 0 (by decide)
  simp only [rank,if_pos u,if_neg v,if_neg terminal.2.2.1,if_neg gapped.2.2.1]
  decide +kernel

end Example
end R5ZRaiseDescBT
