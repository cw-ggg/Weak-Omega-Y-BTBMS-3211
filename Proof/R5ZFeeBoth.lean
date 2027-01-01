import R5ZFeeBareExit
/-! §10.5 高位首败的两个紧后孩子都已到次行。主点装配只用这一条饱和分支。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Fee
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {q r i d j x m : ℕ} {b H h : Addr}
    {M : Sheet α} {C : Cash α} {R : Receipts α} {stop : ℕ → ℕ}

theorem at_next (o : A.Ordered) (b : A h q x) : A h q (q+1) := by
  rcases (Nat.succ_le_of_lt (Table.lt b)).eq_or_lt with e|e
  · subst x;exact b
  by_contra n
  obtain ⟨i,t,l,u,_⟩ := o e (Nat.lt_succ_self q) b n
  omega

theorem both_second (s : Anchors A) (o : A.Ordered) (f : First A q d j)
    (z : publicAt A q) (b : A h q (q+d)) (t : secondRow < h) :
    A secondRow q (q+1) ∧ A secondRow (q+d) (q+d+1) := by
  have x := s.active o z b t
  have k := at_next o (s.supplied o x b t).1
  obtain ⟨_,w⟩ := f.forecast
  have a := w.next f.over.start le_rfl k
  rw [second_fixed (s.at_public o b t).2,Nat.add_right_comm q 1 d] at a
  exact ⟨k,a⟩

/-- `graded_letters.py` 对公用主点的首个饱和分支。 -/
def StrongChild (A : Table) (plus : ℕ → Prop) :=
  ∀ ⦃x m h⦄, A publicRow 2 x → Pieces.Issuer A x m h → A secondRow x (x+1) → plus x

theorem StrongChild.ordinary (k : StrongChild A R.plus) (s : Anchors A) (o : A.Ordered) (e : publicAt A x)
    (v : A secondRow x (x+1)) (stop : ℕ → ℕ) : published R A stop secondRow x = aboveBare R A x := by
  rw [published]
  cases p : principal A x with
  | none => rfl
  | some y =>
    obtain ⟨m,h⟩ := y
    have b := principal_iff.mp p
    have t := (s.positive o b.last.paid.1 b.positive).2.trans_lt (Table.lt b.last.paid.1)
    have a := k (e.resolve_left t.ne') b v
    have n : ¬ Lowered A x m h := fun w => first_lt.not_ge (w.1.high v)
    dsimp only
    rw [if_pos a,if_neg n];rfl

def publicDue (R : Receipts α) (A : Table) (stop : ℕ → ℕ) (q x : ℕ) :=
  amount (later q (published R A stop secondRow x))

def publicRest (R : Receipts α) (A : Table) (stop : ℕ → ℕ) (q x : ℕ) :=
  earlier q (published R A stop secondRow x)

structure PublicExit (R : Receipts α) (A : Table) (stop : ℕ → ℕ) (q d : ℕ) : Prop where
  query : publicRest R A stop q (q+d) = scan (publicDue R A stop q (q+d)) [] (published R A stop secondRow q)
  needs : DueOld A q (q+d) ↔ publicDue R A stop q (q+d) < amount (published R A stop secondRow q)
  closed : ¬ DueOld A q (q+d) → publicRest R A stop q (q+d) = []

theorem BareExit.read (w : BareExit R A q d) (k : StrongChild A R.plus) (s : Anchors A) (o : A.Ordered)
    (f : First A q d j) (z : publicAt A q) (b : A h q (q+d)) (t : secondRow < h) (stop : ℕ → ℕ) :
    PublicExit R A stop q d := by
  obtain ⟨u,v⟩ := both_second s o f z b t
  have p := k.ordinary s o z u stop
  have y := k.ordinary s o (.inr (s.active o z b t)) v stop
  constructor
  · rw [publicRest,publicDue,p,y];exact w.query
  · rw [publicDue,p,y];exact w.needs
  rw [publicRest,y];exact w.closed
end
end R5Z.Fee
