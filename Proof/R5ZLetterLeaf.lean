import R5ZLetterLoop

/-! 单叶复合接口。最后一步从输入逐格逆搬，首枚字母求全高词用原生比较定义。 -/
set_option autoImplicit false
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t r v w : Expr} {l m : Blocks}

theorem loop_fast (u : w.val = [1,2] ∨ Strong w) (q : Relative w) : Loop w s ↔ Fast w s := by
  rcases u with h|h
  · have b : len w = 2 := by unfold len;rw [h];rfl
    rw [Loop,Fast,if_pos b,if_pos h]
  refine ⟨fun a => ?_,Fast.loop h⟩
  obtain ⟨_,b,_⟩ := fast_exists (.inr h) q
  rwa [a.unique (b.loop h)]

theorem loop_exists (u : w.val = [1,2] ∨ Strong w) (q : Relative w) : ∃! s, Loop w s := by
  simp only [loop_fast u q];exact fast_exists u q

theorem loop_sound (u : w.val = [1,2] ∨ Strong w) (q : Relative w) (b : Loop w s) :
    Generated s ∧ rank s = rank w := fast_sound u q ((loop_fast u q).mp b)

theorem loop_order (u : Strong w) (q : Relative w) (h : Strong v) (g : Relative v)
    (f : Loop w s) (b : Loop v r) : Dynamics.Lex s r ↔ Dynamics.Lex w v :=
  primitive_order u q h g ((fast_primitive (.inr u) q).mp ((loop_fast (.inr u) q).mp f))
    ((fast_primitive (.inr h) g).mp ((loop_fast (.inr h) g).mp b))

theorem loop_inverse (e : Epsilon s) : DirectStrong s t ↔ Strong t ∧ Relative t ∧ Loop t s := by
  rw [fast_inverse e]
  exact and_congr_right fun u => and_congr_right fun q => (loop_fast (.inr u) q).symm

def Leaf (l : Blocks) (s : Expr) := Pieces l ∧ Sorted l ∧
  ∃ t, Join l t ∧ Strong t ∧ Relative t ∧ Loop t s

theorem leaf_recover : Leaf l s ↔ Recover l s := by
  unfold Leaf Recover
  refine and_congr_right (fun _ => and_congr_right (fun _ => exists_congr (fun t => and_congr_right ?_)))
  exact fun _ => and_congr_right fun u => and_congr_right fun q => loop_fast (.inr u) q

theorem leaf_inverse : Leaf l s ↔ Epsilon s ∧ Entry s l := leaf_recover.trans recover_inverse

theorem leaf_total (a : Admissible l) : ∃! s, Leaf l s := by
  simp only [leaf_recover];exact recover_total a

theorem leaf_order (a : Leaf l s) (b : Leaf m t) : Before l m ↔ Dynamics.Lex s t :=
  recover_order (leaf_recover.mp a) (leaf_recover.mp b)
end R5Z.Letter
