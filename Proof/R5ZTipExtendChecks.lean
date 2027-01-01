import R5ZTipExtend

namespace R5ZTipExtend.Checks
open R5Z.Cantor R5Z.Cantor.Codec
open R5ZTipOrder (Shift)
open R5ZTipStruct (Tip)
open BTBMS (Forest)

/-- 起点从 2 增到 5，同时在双宿主之前插入一个新头。 -/
def jump (i : ℕ) := if i < 2 then i else i+4

theorem displaced : Shift 2 5 ([.dual] : List (Tip (List ℕ))) ([.dual] : List (Tip Forest))
    [.odd 0 [] [],.dual] [.odd 0 [] [],.dual] jump := by
  refine ⟨fun _ e => if_pos e,?_,?_⟩
  · intro i j e
    unfold jump;split_ifs <;> omega
  intro i x y h k
  have u := (List.getElem?_eq_some_iff.mp h).choose
  simp only [List.length_cons,List.length_nil] at u
  obtain rfl : i = 0 := by omega
  exact ⟨1,rfl,h,k⟩

theorem tags :
    relabel words jump (words.tag 1) = some (words.tag 1) ∧
    relabel forests jump (forests.tag 1) = some (forests.tag 1) ∧
    relabel words jump (words.tag 2) = some (words.tag 6) ∧
    relabel forests jump (forests.tag 2) = some (forests.tag 6) :=
  ⟨tag words_ok jump 1,tag forests_ok jump 1,tag words_ok jump 2,tag forests_ok jump 2⟩

theorem vacant : Shift 2 5 ([] : List (Tip Forest)) ([] : List (Tip (List ℕ)))
    [.dual] [.dual] id := by
  refine ⟨fun _ _ => rfl,strictMono_id,?_⟩
  intro i x y h
  simp at h
end R5ZTipExtend.Checks
