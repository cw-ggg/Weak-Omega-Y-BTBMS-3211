import R5WBlocksRead

/-! Empty columns cut a word into intervals. The tag of a position counts
roots through that position, including the root itself. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5WBlocks
open R5WInternal R5WCode OneY.PairPTO.ACA Geo Second Classical
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)

def roots : Scan where
  hit B z := len B (get B (B.left z) (B.right z)) = B.zero
  test := (len_pr (get_pr Raw.PR.id.left Raw.PR.id.right)).eq Raw.PR.zero

theorem sees_iff (x i : N) : roots.sees R x i ↔ len R (get R x i) = R.zero := by
  simp only [Scan.sees,roots,R.left_pair,R.right_pair]

theorem origin {m : Nat} {x : N} (p : Physical R m x) (h : R.zero < len R x) :
    roots.sees R x R.zero := by
  rw [sees_iff]
  refine le_antisymm (le_of_not_gt ?_) (zero_le R _)
  intro l
  obtain ⟨_,_,_,init,law⟩ := p
  obtain ⟨pos,bound,_⟩ := (law _ _ init).2.2.2 _ h _ l |>.1
  rw [add,PA.Arithmetic.add_zero] at bound
  exact pos.not_ge bound

def total (x : N) := roots.count R x (len R x)
def tag (x i : N) := roots.count R x (R.S i)
def Inside (x j i : N) := i < len R x ∧ tag R x i = R.S j

theorem tag_mono (x : N) : Monotone (tag R x) := fun _ _ e =>
  roots.mono R _ ((next R).mpr ((lt_next R).mpr e))

theorem start_in {x i j : N} (e : i < len R x) (hit : roots.sees R x i)
    (v : roots.count R x i = j) : Inside R x j i := by
  refine ⟨e,?_⟩
  rw [tag,roots.step R,if_pos hit,v]

theorem before {x i j s : N} (a : Inside R x j i) (h : roots.count R x s = j) : s ≤ i := by
  by_contra! l
  have b := roots.mono R x ((next R).mpr l)
  rw [← tag,a.2,h] at b
  exact lt_irrefl _ ((next R).mp b)

theorem in_range {x i j : N} (a : Inside R x j i) : j < total R x := by
  apply (next R).mp
  rw [← a.2]
  exact roots.mono R x ((next R).mpr a.1)

theorem convex {x i j k s : N} (l : Inside R x j i) (r : Inside R x j k)
    (a : i ≤ s) (b : s ≤ k) : Inside R x j s :=
  ⟨b.trans_lt r.1,le_antisymm ((tag_mono R x b).trans_eq r.2) (l.2.symm.trans_le (tag_mono R x a))⟩

theorem exists_block_from_root {x i : N} (p : R.zero < len R x → roots.sees R x R.zero) (h : i < len R x) :
    ∃! j, Inside R x j i := by
  have pos := roots.strict R (p ((zero_le R i).trans_lt h))
    ((lt_next R).mpr (zero_le R i))
  rw [roots.init R,← tag] at pos
  rcases R.cases_num (tag R x i) with z|⟨j,e⟩
  · exact (pos.ne' z).elim
  exact ⟨j,⟨h,e⟩,fun _ a => R.succ_injective (a.2.symm.trans e)⟩

theorem exists_block {m : Nat} {x i : N} (p : Physical R m x) (h : i < len R x) :
    ∃! j, Inside R x j i :=
  exists_block_from_root R (origin R p) h

theorem counts_agree {x y r : N} (p : Agree R x y r) :
    ∀ i ≤ r, roots.count R x i = roots.count R y i := by
  apply induction_num R ((R.M.idFn.le (R.M.K r)).imp
    ((roots.admitted R x).eq (roots.admitted R y)))
  · intro; rw [roots.init R,roots.init R]
  intro i ih h
  have l := (next R).mp h
  rw [roots.step R,roots.step R,ih l.le,sees_iff,sees_iff,p i l]

theorem shared {x y r : N} (p : Agree R x y r) (sx : r ≤ len R x) (sy : r ≤ len R y)
    (j i : N) (l : i < r) : Inside R x j i ↔ Inside R y j i := by
  rw [Inside,Inside,and_iff_right (l.trans_le sx),and_iff_right (l.trans_le sy),tag,tag,
    counts_agree R p _ ((next R).mpr l)]

def EqualSlice (x y j : N) := (∀ i, Inside R x j i ↔ Inside R y j i) ∧
  ∀ i, Inside R x j i → get R x i = get R y i

theorem past {x j i r : N} (a : Inside R x j i) (h : R.S j < tag R x r) : i < r :=
  lt_of_not_ge fun l => h.not_ge ((tag_mono R x l).trans_eq a.2)

end
end R5WBlocks
