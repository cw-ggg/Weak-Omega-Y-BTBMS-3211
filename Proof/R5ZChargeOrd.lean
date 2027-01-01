import R5ZChargeRun
import Mathlib.SetTheory.Ordinal.Principal
/-! 将 (3.3) 的局部实现解释为真正的序数和与幂。在给定低尾解读和任意 ε 数表上计算。 -/
set_option autoImplicit false
namespace R5Z.Charge
open Ordinal
open scoped Ordinal
variable {α : Type}

structure Table (α : Type) where
  old : List α → Ordinal.{0}
  leaf : ℕ → Ordinal.{0}
  zero : old [] = 0
  positive : ∀ l, l ≠ [] → 0 < old l
  fixed : ∀ h, ω ^ leaf h = leaf h

namespace Table
variable (T : Table α)
noncomputable def eval : Code α → Ordinal.{0} :=
  Code.rec (motive := fun _ => Ordinal.{0}) T.old T.leaf (fun _ _ a b => ω ^ a + b)

noncomputable def val : Layer α → Ordinal.{0} :=
  Layer.rec (motive := fun _ => Ordinal.{0}) T.old (fun h _ _ a b => ω ^ (T.leaf h + a) + b)

theorem val_tree (h : ℕ) (u v : Layer α) :
    T.val (.tree h u v) = ω ^ (T.leaf h + T.val u) + T.val v := rfl

theorem val_positive {u : Layer α} (p : u ≠ .low []) : 0 < T.val u := by
  cases u with
  | low l => exact T.positive l (fun e => p (congrArg Layer.low e))
  | tree h u v => rw [val_tree]; exact (opow_pos _ omega0_pos).trans_le le_self_add

theorem eval_put (e v : Code α) : T.eval (put e v) = ω ^ T.eval e + T.eval v := by
  unfold put
  split
  · next h =>
    change T.leaf h = ω ^ T.leaf h + T.old []
    rw [T.fixed,T.zero,add_zero]
  rfl

theorem drop_witness {h : ℕ} {u : Layer α} (a : dropHead h u = true) :
    ∃ t v, u = .tree h t v ∧ t ≠ .low [] := by
  unfold dropHead at a
  split at a
  · contradiction
  · next i t v ne =>
    obtain rfl : i = h := eq_of_beq a
    exact ⟨_,_,rfl,ne⟩
  contradiction

theorem eval_charge {u : Layer α} (h : ℕ) (ih : T.eval (pack u) = T.val u) :
    T.eval (charge h (pack u)) = T.leaf h + T.val u := by
  unfold charge
  split
  · next a =>
    rw [← dropHead_eq] at a
    obtain ⟨t,v,rfl,z⟩ := drop_witness a
    rw [ih,val_tree,← add_assoc]
    have b : T.leaf h < ω ^ (T.leaf h + T.val t) :=
      (T.fixed h).symm.trans_lt ((isNormal_opow one_lt_omega0).strictMono
        (lt_add_of_pos_right _ (T.val_positive z)))
    rw [add_omega0_opow b]
  rw [eval_put,ih]
  exact congrArg (· + T.val u) (T.fixed h)

theorem eval_pack (t : Layer α) : T.eval (pack t) = T.val t := by
  induction t with
  | low => rfl
  | tree h u v iu iv => rw [pack_tree,eval_put,T.eval_charge h iu,iv,val_tree]

theorem eval_encode {n : ℕ} {t : Layer α} (b : sizeOf t ≤ n) :
    T.eval (encode n t) = T.val t := by rw [encode_ok b,eval_pack]

theorem eval_decode {n : ℕ} {c : Code α} (ok : Reduced c) (b : sizeOf c ≤ n) :
    T.val (decode n c) = T.eval c := by rw [decode_ok b,← eval_pack,pack_read ok]

/-- 同名首项左加严格保序，任意后续普通尾的值都参与比较。 -/
theorem compare_charge (h : ℕ) (u v : Layer α) :
    T.eval (charge h (pack u)) < T.eval (charge h (pack v)) ↔ T.val u < T.val v := by
  rw [T.eval_charge h (T.eval_pack u),T.eval_charge h (T.eval_pack v),add_lt_add_iff_left]

end Table
end R5Z.Charge
