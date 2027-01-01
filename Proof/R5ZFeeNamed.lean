import R5ZFeePathNames
/-! 任一真后段的实付父都有对应次行名。先将结余的这一性质沿收费行送至整列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2020000
namespace R5Z.Fee
open OY OY.Projection OY.Physical OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {r i x m q j d : ℕ} {A : Table}
    {h g b c H : Addr} {R : Receipts α} {M : Sheet α} {C : Cash α} {stop : ℕ → ℕ}
    {X : List ℕ} {ok : Addr → Prop} {D P : List (Slot α)}

def Named (A : Table) (x q : ℕ) (D : List (Slot α)) :=
  ∀ t ∈ D, (ofLex t).1 < q ∧ (ofLex t).1 ∈ pathOf A x

omit [LinearOrder α] [OrderBot α] in
theorem Named.one (l : i < q) (e : i ∈ pathOf A x) (a : Letter α) : Named A x q [mark i a] := by
  intro _ z;obtain rfl := List.mem_singleton.mp z;exact ⟨l,e⟩

omit [LinearOrder α] [OrderBot α] in
theorem Named.wider (n : Named A x m D) (u : m ≤ q) : Named A x q D :=
  fun _ y => ⟨(n _ y).1.trans_le u,(n _ y).2⟩

omit [OrderBot α] in
theorem Named.add (n : Named A x q P) (v : Named A x q D) : Named A x q (credit P D) :=
  fun t y => (credit_mem y).elim (n t) (v t)

omit [OrderBot α] in
theorem Named.reduced (n : Named A x q D) : Named A x q (reduce D) := fun t y => n t (reduced_mem y)

theorem Named.cut (n : Named A x q D) (K : α) : Named A x q (cutTail K D) := by
  induction D with
  | nil => exact n
  | cons a D ih =>
    intro t y
    rw [cutTail,List.mem_cons] at y
    rcases y with rfl|y
    · exact n a List.mem_cons_self
    split at y
    · contradiction
    exact ih (fun t y => n t (List.mem_cons_of_mem _ y)) _ y

omit [LinearOrder α] [OrderBot α] in
theorem Named.previous (n : Named A j q D) (w : A h x j) (t : secondRow ≤ h) (q0 : q ≤ x) :
    Named A x q D := fun _ y => ⟨(n _ y).1,restore_path w t ((n _ y).1.trans_le q0) (n _ y).2⟩

theorem paid_named (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 x) (t : Trace (col A x) x ok X)
    (u : ∀ ⦃a b⦄, ok a → a ≤ b → ok b) (f : ∀ ⦃a⦄, ok a → secondRow < a)
    (bound : ∀ ⦃i h⦄, ok h → A h i x → i < q)
    (k : ∀ ⦃m H⦄, LastPaid A x m H → 0 < H.deg → Named A x (m+1) (R.owed x m H)) :
    Named A x q (R.paid A x ok X) := by
  induction X generalizing ok with
  | nil => intro _ y;contradiction
  | cons i X ih =>
    by_cases b : X = []
    · subst X
      obtain ⟨h,p,y,a⟩ := trace_last t u
      rw [Receipts.paid_last _ p,Receipts.final]
      have w := bound y a.paid.1
      split
      · exact Named.one w (s.supplied o z a.paid.1 (f y)).2 _
      next t => exact (k a (Nat.pos_of_ne_zero t)).wider w
    cases t with
    | cons a t =>
      rw [Receipts.paid_step _ (head_pick (A.fits _) a) b]
      exact (Named.one (bound a.allow a.bit) (s.supplied o z a.bit (f a.allow)).2 _).add
        (ih t (fun ⦃_ _⦄ y l => ⟨u y.1 l,y.2.trans_le l⟩) (fun ⦃_⦄ y => f y.1)
          (fun ⦃_ _⦄ y => bound y.1))
end
end R5Z.Fee
