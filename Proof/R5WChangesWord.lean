import R5WChangesRoute
import R5WBlocksRead

/-! First differences in padded rows indexed by the model's own numbers.
The compressed prefix can discard any number of earlier low slots. -/
set_option autoImplicit false
namespace R5WChanges
open R5WInternal R5WCode OneY.PairPTO.ACA Second
variable {I A B : Type} [LinearOrder I] [LinearOrder A] [LinearOrder B]

def Diff (u v : I → A) := ∃ i, (∀ j, j < i → u j = v j) ∧ u i < v i

def Before (u v : I → A) (x y : B) := Diff u v ∨ u = v ∧ x < y

/-- A normal append preserves a prefix and ends in the new letter. -/
structure Push (p w : I → WithBot A) (a : A) (k : I) : Prop where
  pre : ∀ i, i < k → w i = p i
  last : w k = ↑a
  low : ∀ i, i < k → ↑a ≤ w i
  endAt : ∀ i, k < i → w i = ⊥

variable {p w q r : I → WithBot A} {a b : A} {k l : I}

theorem Push.unique (x : Push p w a k) (y : Push q w b l) : a = b := by
  rcases lt_trichotomy k l with h|h|h
  · exact (WithBot.coe_ne_bot (y.last.symm.trans (x.endAt _ h))).elim
  · exact WithBot.coe_eq_coe.mp (x.last.symm.trans ((congrArg w h).trans y.last))
  exact (WithBot.coe_ne_bot (x.last.symm.trans (y.endAt _ h))).elim

/-- If appending b to a smaller prefix overshoots the threshold ending
in a, then b exceeds a. No induction over the external order is used. -/
theorem Push.over (x : Push p w a k) (y : Push q r b l) (old : Diff q w) (over : Diff w r) :
    a < b := by
  obtain ⟨i,f,h⟩ := old
  obtain ⟨j,g,d⟩ := over
  have jl : j = l := by
    rcases lt_trichotomy j l with e|e|e
    · rw [y.pre _ e] at d
      rcases lt_trichotomy i j with t|rfl|t
      · exact (h.ne ((y.pre _ (t.trans e)).symm.trans (g _ t).symm)).elim
      · exact (lt_asymm d h).elim
      exact (d.ne (f _ t).symm).elim
    · exact e
    rw [y.endAt _ e] at d; exact (d.not_ge bot_le).elim
  subst j
  rw [y.last] at d
  have il : l ≤ i := le_of_not_gt fun e => h.ne ((y.pre _ e).symm.trans (g _ e).symm)
  have ik : i ≤ k := by
    apply le_of_not_gt
    intro e
    rw [x.endAt _ e] at h; exact h.not_ge bot_le
  apply WithBot.coe_lt_coe.mp
  exact lt_of_le_of_lt ((il.trans ik).eq_or_lt.elim (fun e => e.symm ▸ x.last.ge) (x.low _)) d

section Model
variable [Zero I] {W : Nat → I → I → Prop} (R : RawModel W)
  {u v : I → A} {x y : B}

theorem head_le (h : Before u v x y) : u R.zero ≤ v R.zero := by
  rcases h with ⟨i,f,d⟩|⟨rfl,_⟩
  · have z : R.zero ≤ i := by rw [R.z]; exact R.M.zero _
    rcases z.eq_or_lt with rfl|l
    · exact d.le
    exact (f _ l).le
  exact le_rfl

theorem head_lt (h : u R.zero < v R.zero) : Before u v x y := by
  refine .inl ⟨R.zero,fun j l => ?_,h⟩
  rw [R.z] at l; exact (l.not_ge (R.M.zero _)).elim

theorem strip (h : Before u v x y) (same : u R.zero = v R.zero) :
    Before (u ∘ R.S) (v ∘ R.S) x y := by
  rcases h with ⟨i,f,d⟩|⟨rfl,w⟩
  · rcases R.cases_num i with rfl|⟨j,rfl⟩
    · exact (d.ne same).elim
    refine .inl ⟨j,fun t l => f _ ?_,d⟩
    rw [R.s,R.M.lt_next_iff,R.M.next]; exact l
  exact .inr ⟨rfl,w⟩

theorem add_left (a i : I) : add R (R.S a) i = add R a (R.S i) := by
  have e := add_fn R (R.M.K (R.S a)) R.M.idFn
  have d := add_fn R (R.M.K a) (R5WBlocks.number_fn R Raw.PR.id.succ)
  refine R5WBlocks.induction_num R (e.eq d) ?_ ?_ i
  · simp only [add,PA.Arithmetic.add_zero,PA.Arithmetic.add_step]
  intro j h
  unfold add
  rw [PA.Arithmetic.add_step,PA.Arithmetic.add_step _ _ (R.S j)]
  exact congrArg R.S h
end Model
end R5WChanges
