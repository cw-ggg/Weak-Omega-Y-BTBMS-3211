import R5WRebaseLetter

/-! A numerical one-empty residual is its edited root followed by the identical body. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WRebase
open R5WCode R5WInternal R5WPool R5WBlocks R5WBranches OneY.PairPTO.ACA Second
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m) {f g x y z i k : N}

theorem live_zero (h : R.right z < len R (layer R z)) : present R z R.zero := by
  unfold present
  dsimp only
  rw [show add R (R.right z) R.zero = R.right z from (PA.numbers R.toRaw).add_zero _]
  refine ⟨h,?_⟩
  by_cases p : roots.sees R (layer R z) (R.right z)
  · refine .inl ⟨p,?_⟩
    simp only [active,raw,R.left_pair,R.right_pair,add,PA.Arithmetic.add_zero]
    exact start_in R h p rfl
  exact .inr ⟨p,fun _ l e => (e.not_ge ((lt_next R).mp l)).elim⟩

theorem live_down (p : present R z k) (a : i < k) : present R z i := by
  have l := shift_strict R (R.right z) a
  refine ⟨l.trans p.1,?_⟩
  rcases p.2 with ⟨r,t⟩|⟨r,t⟩
  · refine .inl ⟨r,?_⟩
    simp only [active,raw,R.left_pair,R.right_pair] at t ⊢
    apply convex R (start_in R ((base_le R _ _).trans_lt (l.trans p.1)) r rfl) t (base_le R _ _) l.le
  exact .inr ⟨r,fun j h => t j ((lt_next R).mpr (((lt_next R).mp h).trans l.le))⟩

theorem unchanged (z f B : N) (l : R.zero < i) : paidCol R z f B i = value R z f B i := by
  simp only [paidCol,value,l.ne',false_and,if_false]

abbrev paidRoot (x f B : N) := paidCol R (loc R x) f B R.zero

theorem paid_cases (f g B : N) (l : col R x < len R (word R x)) (r : col R y < len R (word R y)) :
    PaidLT R D (loc R x) f (loc R y) g B ↔
      EarlierCol R D (paidRoot R x f B) (paidRoot R y g B) ∨
      paidRoot R x f B = paidRoot R y g B ∧ BodyLT R D x f y g B := by
  have a := live_zero R (z := loc R x) l
  have b := live_zero R (z := loc R y) r
  constructor
  · rintro ⟨k,h,t,p,d⟩
    rcases (zero_le R k).eq_or_lt with e|lt
    · subst k;exact .inl (d.resolve_left (not_not.mpr a))
    refine .inr ⟨(p _ lt b).2,k,h,lt,t,?_,?_⟩
    · intro i u v w
      simpa only [unchanged R _ _ _ v] using p i u w
    simpa only [unchanged R _ _ _ lt] using d
  rintro (h|⟨same,k,h,lt,t,p,d⟩)
  · exact ⟨R.zero,(zero_le R _).trans_lt r,b,fun i e => ((zero_le R _).not_gt e).elim,.inr h⟩
  refine ⟨k,h,t,?_,by simpa only [unchanged R _ _ _ lt] using d⟩
  intro i l z
  rcases (zero_le R i).eq_or_lt with e|gt
  · subst i;exact ⟨a,same⟩
  simpa only [unchanged R _ _ _ gt] using p i l gt z
end
end R5WRebase
