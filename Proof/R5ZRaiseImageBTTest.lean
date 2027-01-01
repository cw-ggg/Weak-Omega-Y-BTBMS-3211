import R5ZRaiseImageBT
import R5ZRaiseDescBTTest
set_option maxHeartbeats 2100000
namespace R5ZRaiseImageBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZRaisedBT R5ZRaiseDescBT
open R5ZTreeBT (book depth raiseHead)
open R5Z.Cantor hiding pair
open R5Z.Cantor.Codec (forests forests_ok forest_ready)
open R5ZRenameBT (On Graph Result)
variable {d e y z : Forest} {S : List Forest} {w : List Forest} {b : Book}

namespace Test
open R5ZRaisedBT.Test
open R5ZRaiseDescBT.Example (spare)

theorem empty_iff (b : Book) : (∃! d, book d = b ∧ encode d = some []) ↔ b = ⟨[],[]⟩ := by
  rw [image_iff]
  constructor
  · rintro ⟨u,_⟩
    have g := congrArg List.length u.full
    change 0 = (labels _).length at g;rw [labels,List.length_map,List.length_range] at g
    have i := List.length_eq_zero_iff.mp (show b.high.length = 0 by omega)
    have j := List.length_eq_zero_iff.mp (show b.old.length = 0 by omega)
    exact congrArg₂ Named.Books.mk i j
  rintro rfl
  exact ⟨⟨⟨⟨forests_ok,Named.forests_order,⟨.nil,by simp,by simp⟩,.nil⟩,by simp⟩,.inl rfl,rfl⟩,by simp [Strict]⟩

theorem unused (u : Input b w) (k : atoms (dropBase (joinLetters w)) = []) : b = ⟨[],[]⟩ := by
  have h := congrArg List.length (k.symm.trans u.full)
  rw [labels,List.length_nil,List.length_map,List.length_range] at h
  exact congrArg₂ Named.Books.mk (List.length_eq_zero_iff.mp (by omega)) (List.length_eq_zero_iff.mp (by omega))

theorem no_gap {i j : ℕ} (u : Input b w) (m : forests.tag j ∈ atoms (dropBase (joinLetters w))) (l : i < j) :
    forests.tag i ∈ atoms (dropBase (joinLetters w)) := by
  rw [u.full] at m ⊢
  obtain ⟨k,p,g⟩ := label_mem.mp m
  obtain rfl := forest_ready.tag_order.injective g
  exact label_mem.mpr ⟨i,l.trans p,rfl⟩

/- 单高名和空尾、同一上层词配不同实际书册、重号、同胞重复。 -/
#guard decode 0 ⟨[],[]⟩ [] == some R5ZRaisedBT.Test.first
#guard decode 0 ⟨[],[]⟩ [R5ZRaisedBT.Test.first,R5ZRaisedBT.Test.first] == some repeated
#guard decode (depth innerKid) ⟨[R5ZRaisedBT.Test.first],[]⟩ [target] == some innerKid
#guard decode (depth spare) (book spare) [target] == some spare
#guard (book spare).old != (book target).old
#guard (book spare).high == []
#guard encode (.node [doubleRoot,twice 1,pair 2,pair 2]) != none
#guard ((encode (.node [doubleRoot,twice 1,pair 2,pair 2])).bind
  (decode 3 ⟨[R5ZRaisedBT.Test.first],[]⟩)) == some (.node [doubleRoot,twice 1,pair 2,pair 2])
#guard decode (depth innerKid+1) (book innerKid) [target] == none
#guard decode (depth spare) (book spare) [] == none
end Test
end R5ZRaiseImageBT
