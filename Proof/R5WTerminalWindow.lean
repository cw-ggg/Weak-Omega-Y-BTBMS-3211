import R5WTerminalLive
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WTerminal
open OneY.PairPTO.ACA R5WInternal R5WBranches R5WPool R5WBlocks R5WHistory R5WFreeze
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {x z y w j : N}

def Span (z j : N) := ∀ k < R.S j, col R z < k → R.zero < len R (get R (word R z) k) ∧
  phys R z < R.left (get R (get R (word R z) k) R.zero)

def Anchor (z y : N) := col R z < col R y ∧ col R y < len R (word R z) ∧
  replace R z (col R y) = y ∧ Span R z (col R y)

theorem anchor_pr : Raw.PRPred (fun A v => Anchor A (A.left v) (A.right v)) := by
  have u := Raw.PR.id.left
  have v := Raw.PR.id.right
  have z := loc_pr.comp u
  have y := loc_pr.comp v
  have j := y.right
  have c := get_pr (z.left.left.comp u) v
  have r := (z.right.comp u).lt v
  have s := (r.imp ((Raw.PR.zero.lt (len_pr c)).and
    ((phys_pr.comp u.left).lt (get_pr c Raw.PR.zero).left))).allBound j.succ
  refine ((z.right.lt j).and ((j.lt (len_pr z.left.left)).and
    (((replace_pr.comp (u.pair j)).eq v).and s))).of_iff ?_
  intro M _ _ V A i
  simp only [Anchor,Span,col,word,layer,A.left_pair,A.right_pair]

theorem span (seen : Seen R x (R5WBranches.base R z) (word R z)) (h : Inspect R x) (s : Readable R x)
    (lt : col R z < j) (lj : j < len R (word R z)) {i : N}
    (p : Parent R (get R (word R z) j) i (phys R z)) : Span R z j := by
  obtain ⟨u,ls,len',_,g⟩ := seen
  let b := R5WBranches.base R z
  let a := add R b j
  have l : a < len R u := by rw [len']; exact shift_strict R _ lj
  have va : phys R z < a := shift_strict R _ lt
  have e : get R u a = get R (word R z) j := g _ lj
  obtain ⟨_,v⟩ := h.laws s ls l (base_le R _ _) (k := i) (by rw [e];exact p.1)
  have eq := first_eq R v.parent (e.symm ▸ p : Parent R (get R u a) i (phys R z))
  have path : Above R u a (phys R z) := eq ▸ v.above
  intro k lk ik
  have le := (lt_next R).mp lk
  have w : Above R u (add R b k) (phys R z) := by
    rcases le.eq_or_lt with rfl|q
    · exact path
    exact h.continuous s ls l (base_le R _ _) va path (shift_strict R _ ik) (shift_strict R _ q)
  obtain ⟨q,_,first,via⟩ := w
  unfold FirstEdge at first
  rw [show get R u (add R b k) = _ from g _ (le.trans_lt lj)] at first
  exact ⟨first.1,by rw [first.2,lt_next];exact via_le R via⟩

theorem span_step (seen : Seen R x (R5WBranches.base R z) (word R z)) (h : Inspect R x) (s : Readable R x)
    (st : Step R z y) : Span R z (col R y) := by
  have r := st.2.2.2.2
  have w := st.2.2.1
  have a : word R y = word R z := by rw [word,w,layer,site,R.left_pair,R.left_pair]
  unfold row at r;rw [a] at r
  rcases r with v|v <;> exact span R seen h s st.1 st.2.1 v.2

theorem join (lo : col R z < col R y) (same : word R z = word R y ∧ R5WBranches.base R z = R5WBranches.base R y)
    (a : Span R z (col R y)) (b : Span R y j) : Span R z j := by
  have e : phys R z < phys R y := by
    change add R (R5WBranches.base R z) (col R z) < add R (R5WBranches.base R y) (col R y)
    rw [same.2]; exact shift_strict R _ lo
  intro k h l
  rcases le_or_gt k (col R y) with u|v
  · exact a _ ((lt_next R).mpr u) l
  rw [same.1]; exact ⟨(b _ h v).1,e.trans (b _ h v).2⟩

theorem inside (lo : col R z < j) (lt : j < len R (word R z)) (s : Span R z j) :
    ∃ k < len R (word R z), add R (col R z) k = j ∧ present R (loc R z) k := by
  obtain ⟨k,e⟩ := shift_onto R _ _ lo.le
  refine ⟨k,((shift_ge R _ k).trans_eq e).trans_lt lt,e,?_⟩
  unfold present; dsimp only; rw [show add R (R.right (loc R z)) k = j from e];refine ⟨lt,?_⟩
  by_cases h : roots.sees R (word R z) (col R z)
  · left
    refine ⟨h,?_⟩
    unfold active R5WPool.raw Inside
    simp only [R.left_pair,R.right_pair]
    rw [show add R (R.right (loc R z)) k = j from e]
    refine ⟨lt,?_⟩
    change tag R (word R z) j = R.S (roots.count R (word R z) (col R z))
    have t := (start_in R (lo.trans lt) h rfl).2
    rw [← t]
    refine le_antisymm (le_of_not_gt ?_) (tag_mono R _ lo.le)
    intro bad
    obtain ⟨i,l,v,q⟩ := roots.choose_index R bad
    have a : col R z < i := by
      by_contra! n
      exact (roots.strict R v ((lt_next R).mpr n)).ne q
    exact (s _ l a).1.ne ((sees_iff R _ _).mp v).symm
  exact .inr ⟨h,s⟩
end
end R5WTerminal
