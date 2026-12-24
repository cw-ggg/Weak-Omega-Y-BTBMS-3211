import R5WReselect

/-! 先固定比较程序，再加入依赖该比较程序的任意附加检查。 -/
set_option autoImplicit false
namespace R5WReselectReview
open R5WCode R5WHistory R5KProgram R5WInternal
noncomputable section
variable {n : ℕ}

def base (n : ℕ) : Decoder n := (R5WInternal.available n).choose

def test (n : ℕ) : BitTest (good n) := (R5WInternal.available n).choose_spec.choose

theorem base_spec (n : ℕ) : Certified (base n) (test n) ∧ (base n).Linear :=
  (R5WInternal.available n).choose_spec.choose_spec

def extend (Q : Extra n) : Decoder n :=
  (R5WCrossJoin.joint (base_spec n).1 (base_spec n).2 Q).choose

theorem extended (Q : Extra n) : Certified (extend Q) (test n) ∧ (extend Q).Linear ∧
    R5WCrossJoin.verify (extend Q) Q ∧ (extend Q).compare = (base n).compare := by
  obtain ⟨c,l,v,_,_,e,_⟩ := (R5WCrossJoin.joint (base_spec n).1 (base_spec n).2 Q).choose_spec
  exact ⟨c,l,v,e⟩

theorem compare_eq (Q : Extra n) : (extend Q).compare = (base n).compare :=
  (extended Q).2.2.2
end
end R5WReselectReview
