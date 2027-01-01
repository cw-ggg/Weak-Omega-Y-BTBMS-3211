import R5ZChargeLabel

/-! 单项折叠、等号、严格吸收、混合尾及无叶的边界检验。 -/
set_option autoImplicit false
namespace R5Z.ChargeLabel.Tests
open Cantor Cantor.Form
open Cantor.Small (Label)

theorem single (j : ℕ) : (step j [] Sized.nil).term = atom j := rfl

theorem equal_head : (step 2 [Sized.single 2] Sized.nil).term = more (atom 2) (atom 2) := rfl

theorem strict_head : (step 2 [Sized.join (Sized.single 2) (Sized.single 0)] Sized.nil).term =
    more (more (atom 2) (atom 0)) zero := rfl

theorem low_tail : read 2 (Sized.single 1) = .low [atom 1] := rfl

theorem leafless : read 0 (Sized.join Sized.nil Sized.nil) = .low [zero] := rfl

theorem high_single : read 2 (Sized.single 2) = .tree 0 (.low []) (.low []) := rfl

def mixed : Layer := .tree 0 (.tree 0 (.low [atom 0]) (.low [])) (.low [atom 1])

theorem mixed_write : (writeAt 2 4 mixed).term =
    more (more (more (atom 2) (atom 0)) zero) (atom 1) := rfl

theorem mixed_read : read 2 (writeAt 2 4 mixed) = mixed := rfl

end R5Z.ChargeLabel.Tests
