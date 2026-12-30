import R5SeriesFigureCycleChoice

/-! 每组两列的秩是一次有限 ε 迭代上确界。这里只要求确有相应的末端结构。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Series.Figure.Gate.Cycle
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (child code)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Nest (Matched)
open Fall (Mark four Floor)
open Wave (peak row row_zero row_succ row_one)
open OneY.PairPTO (epsilonAbove)
variable {K j r n m : ℕ} {y v w : GeneratedExpr} {x z t : Cut} {p q s : Data}

noncomputable def jump (a : Ordinal.{0}) := ⨆ n : ℕ, epsilonAbove^[n+1] a

theorem Jump.base (b : Jump K s) : Floor K s := by
  obtain ⟨v,z,_,_,_,_,rfl,h⟩ := b
  exact ⟨v,z,rfl,h.base,h.trace,_,_,h.over,h.mark,by rw [h.col,TBMS.Native.Expr.columns];rfl⟩

theorem Jump.children (b : Jump K s) (n : ℕ) : next (peak s) n = row s (n+1) := by
  obtain ⟨_,_,_,_,_,_,rfl,h⟩ := b
  rw [h.value,raw_next,h.child_eq]

theorem Jump.floor (b : Jump K s) (n : ℕ) : Floor K (row s n) := by
  cases n with
  | zero => rw [row_zero];exact b.base
  | succ n =>
    obtain ⟨_,_,_,_,_,_,rfl,h⟩ := b
    exact ⟨_,_,h.child_eq n,h.proven n⟩

namespace Jump
theorem step (b : Jump K s) (n : ℕ) : (row s n).2 < (row s (n+1)).2 := by
  rw [row_succ]
  obtain ⟨c,d⟩ := (floor b n).matched
  apply (lt c.rank d.rank).mp
  exact (List.lt_iff_lex_lt _ _).mpr (by simpa only [List.append_nil,four] using
    (List.Lex.append_left (fun a b : ℕ => a < b) (t₁:=[]) (t₂:=[4]) .nil (row s n).1))

theorem order (b : Jump K s) : StrictMono (fun n => (row s n).2) := strictMono_nat_of_lt_succ (step b)

theorem under (b : Jump K s) (n : ℕ) : (row s n).2 < (peak s).2 := by
  apply (step b n).trans
  obtain ⟨_,_,_,_,_,_,rfl,h⟩ := b
  rw [h.value,h.child_eq]
  exact (Nest.rank_lt _ _).mp (R5PointAnchor.smaller (by rw [h.column];simp) _)

theorem higher (b : Jump K s) : (four s).2 < (peak s).2 := by rw [← row_one];exact under b 1

theorem bottom_peak (b : Jump K s) : s.2 < (peak s).2 := by have h := step b 0;rw [row_zero,row_one] at h;exact h.trans (higher b)

theorem cofinal (b : Jump K s) (h : q.2 = z.val.val) (l : q.2 < (peak s).2) :
    ∃ n, q.2 ≤ (row s (n+1)).2 := by
  obtain ⟨_,_,_,_,_,t,rfl,d⟩ := b
  rw [d.value,h] at l
  obtain ⟨n,f⟩ := R5PointAnchor.cofinal ((Nest.rank_lt t z).mpr l)
  refine ⟨n,?_⟩
  rw [h,d.child_eq];exact le_of_not_gt fun g => f.not_gt ((Nest.rank_lt _ _).mpr g)

theorem price (b : Jump K (raw v z)) (n : ℕ) :
    ∃ u d, row (raw v z) n = raw u d ∧ R d = epsilonAbove^[n] (R z) := by
  induction n with
  | zero => exact ⟨v,z,row_zero _,rfl⟩
  | succ n ih =>
    obtain ⟨w,t,h,d⟩ := ih
    obtain ⟨_,_,y,x,g,e,m⟩ := (floor b n).rank
    obtain ⟨rfl,rfl⟩ := Nest.raw_inj (g.symm.trans h)
    exact ⟨y,x,by rw [row_succ,e],by rw [m,d,Function.iterate_succ_apply']⟩

theorem rank (b : Jump K s) : ∃ v z w t, s = raw v z ∧ peak s = raw w t ∧
    (∀ n, R (child t n) = epsilonAbove^[n+1] (R z)) ∧ R t = ⨆ n : ℕ, epsilonAbove^[n+1] (R z) := by
  obtain ⟨v,z,_,_,w,t,rfl,d⟩ := (show Jump K s from b)
  have h (n : ℕ) : R (child t n) = epsilonAbove^[n+1] (R z) := by
    obtain ⟨_,_,e,f⟩ := price b (n+1)
    obtain ⟨rfl,rfl⟩ := Nest.raw_inj (e.symm.trans (d.child_eq n));exact f
  refine ⟨_,_,_,_,rfl,d.value,h,?_⟩
  rw [R5PointAnchor.rank_limit (x:=t) ⟨_,_,_,_,d.column⟩]
  exact congrArg iSup (funext h)

theorem next_rank (b : Jump K (raw v z)) : ∃ w t, peak (raw v z) = raw w t ∧ R t = jump (R z) := by
  obtain ⟨_,_,_,_,h,g,_,m⟩ := b.rank
  obtain ⟨rfl,rfl⟩ := Nest.raw_inj h;exact ⟨_,_,g,m⟩

end Jump
end R5Series.Figure.Gate.Cycle
