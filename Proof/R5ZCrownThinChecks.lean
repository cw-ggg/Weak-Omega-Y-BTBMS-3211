import R5ZCrownThin
import R5ZStrongSeed

/-! 两位种子的无界回归族。还用已验证的 strong 消去外层互逆的最后一个参数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.CrownThin
open OmegaY.Normalization (normal)
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr)
open OmegaY.PTO (root)
open Cantor
open Thin (Shape Block)
open Letter (Relative)

theorem strong : Weak.StrongMap StrongRun.strong := fun {_} e =>
  ⟨_,rfl,StrongRun.output_spec e⟩

theorem readback (x : GeneratedExpr) :
    Weak.expand StrongRun.strong crown (Weak.cnf primitive (Roots.raw x)) = Roots.raw x :=
  expand_cnf strong x

theorem writeback (a : Weak.Pack) (h : Normal Y.score a.term) :
    (Weak.cnf primitive (Weak.expand StrongRun.strong crown a)).term = a.term :=
  cnf_expand strong a h

theorem point : Run [1] [1] ∧ crown [1] = [1] := ⟨rfl,rfl⟩

/-- 首块单独只留无 2 的冠，紧随的同形块逐字保留。 -/
theorem twice (j : ℕ) :
    Run [1,2,j+5,2,j+5] [1,j+3,2,j+5] ∧ crown [1,2,j+5,2,j+5] = [1,j+3,2,j+5] := by
  obtain ⟨s,b,_,h,k,e,_⟩ := StrongRun.seed_output j
  have a : Block s := Thin.Head.block (.inr h)
  have z : Shape s := .inr h.toThin
  obtain ⟨t,w⟩ := Thin.make_join h.toThin z 0
  have y : t.val = [1,2,j+5,2,j+5] := by rw [w,Thin.join,b];rfl
  have m : Relative t := (Thin.cons_relative a z w).mpr ⟨k,k,
    Letter.prefix_strict ⟨[2,j+5],by rw [b,y];rfl⟩ (by rw [b,y];simp)⟩
  have u : Shape t := .inr (Thin.join_start h.toThin z w)
  have r : (normal t).val = [1,j+3,2,j+5] := by rw [after_two a z w m,e,b];rfl
  rw [← y,run_iff u m,crownMap u m,r];exact ⟨rfl,rfl⟩

/-- 强前段后紧接 3 时，必须保留整块。 -/
theorem three (j : ℕ) : Run [1,2,j+5,3] [1,j+3,2,j+5,3] ∧
    crown [1,2,j+5,3] = [1,j+3,2,j+5,3] := by
  obtain ⟨s,b,_,h,k,e,_⟩ := StrongRun.seed_output j
  have a : Thin.Head s := .inr h
  have z : Shape (root 0).val := .inr (Thin.Head.block (.inl rfl)).toThin
  obtain ⟨t,w⟩ := Thin.make_join h.toThin z 1
  have y : t.val = [1,2,j+5,3] := by rw [w,Thin.join,b];rfl
  have m : Relative t := (Thin.block_relative a z w).mpr ⟨k,Letter.generated_relative (root 0).property,
    Letter.prefix_strict ⟨[j+5,3],by rw [y];rfl⟩ (by rw [y];exact (by decide : 2 < 4))⟩
  have u := Thin.join_block a.block z w
  have r : (normal t).val = [1,j+3,2,j+5,3] := by
    rw [after_three h.toThin k u m (a:=[]) (by rw [b,y];rfl),e,y]
    change front [1,j+3] ++ [2,j+5,3] = _
    have l := trim (a:=[1,j+3]) (by simp) (d:=[]) (.inl rfl)
    rw [List.append_nil] at l
    rw [l];rfl
  rw [← y,run_iff (.inr u.toThin) m,crownMap (.inr u.toThin) m,r];exact ⟨rfl,rfl⟩

end R5Z.CrownThin
