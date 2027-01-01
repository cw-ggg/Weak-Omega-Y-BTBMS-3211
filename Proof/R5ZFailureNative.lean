import R5ZStarWord
import ScaleReturns
/-! 原生生成域上的首次越界证书。选取失败位置时没有截去旧表后文。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Z.Failure
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr Generated take)
variable {s : Expr} {q d j : ℕ}

theorem local_zero (s : Expr) : Local (code s) 0 ↔ Generated s := by
  rw [← return_iff]
  exact ⟨fun h ⦃_ _ _⦄ => h (Nat.zero_le _),fun h ⦃_ _ _⦄ _ b => h b⟩

theorem First.rejected (w : First (code s) q d j) : ¬ Generated s :=
  fun e => (return_iff _).mpr e w.over

theorem First.prefix (w : First (code s) q d j) : Generated (take s (j+d)) := by
  rw [← return_iff,code_take]
  intro a L k b
  have t := b.bound_end
  rw [take_n] at t
  have z := w.time (b.change ((take_same _ _).symm.restrict (Nat.le_trans t (min_le_left _ _))))
  omega

theorem First.prefix_rejected (w : First (code s) q d j) : ¬ Generated (take s (j+d+1)) := by
  rw [← return_iff,code_take]
  exact fun h => h (w.over.change (take_same _ _))

/-- `j+d` 是原表第一次越界的当事列，`q+d` 为落点。两个试写词在各自内部合格。
    不保证它们从位置 0 重新检查也合格。 -/
structure Witness (s : Expr) (q d j : ℕ) (t v : Expr) (m : ℕ) : Prop where
  bad : First (code s) q d j
  first : Generated (take s (j+d))
  fail : ¬ Generated (take s (j+d+1))
  latest : OY.LastReturn (code s) q (q+d)
  left : q+d < j+d
  right : j+d ≤ q+d+d
  old : s.val.take (q+d+1) = s.val.take (q+d) ++ [m+1]
  next : t.val = s.val.take (q+d) ++ [m+2]
  inside : Local (code t) q
  width : len v = q+d+d+1
  copy_inside : Local (code v) (q+d)
  moved : (code t).Slide (code v) q d (q+d+1)
  agree : v.val.take (j+d) = s.val.take (j+d)
  at_failure : ∃ b c : ℕ, v.val[j+d]? = some b ∧ s.val[j+d]? = some c ∧ b ≤ c

theorem rejected_iff (s : Expr) :
    ¬ Generated s ↔ ∃ q d j t v m, Witness s q d j t v m := by
  refine ⟨fun h => ?_,?_⟩
  · have x : ∃ q d j, (code s).Over q d j := by
      by_contra b
      exact h ((return_iff _).mp (fun ⦃q d j⦄ w => b ⟨q,d,j,w⟩))
    obtain ⟨q,d,j,w⟩ := choose x
    obtain ⟨t,v,m,low,up,lt,r,lv,k,i,c⟩ := star_word w
    obtain ⟨a,b⟩ := w.within (code_order _)
    exact ⟨q,d,j,t,v,m,w,w.prefix,w.prefix_rejected,w.last (code_order _),a,b,low,up,lt,r,lv,k,i,c⟩
  rintro ⟨_,_,_,_,_,_,w⟩; exact w.bad.rejected

theorem generated_iff (s : Expr) :
    Generated s ↔ ∀ q d j t v m, ¬ Witness s q d j t v m := by
  rw [← not_iff_not, rejected_iff]; push Not; rfl

end R5Z.Failure
