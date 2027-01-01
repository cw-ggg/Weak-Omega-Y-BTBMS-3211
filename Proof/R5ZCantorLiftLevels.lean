import R5ZCantorLiftLocal
/-! Recursive depth is measured without comparing the two native budgets. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries.LiftRun
open Named (Books heads)
variable {α : Type} {A : LiftRun α} {F : Face α} {x : α} {n : ℕ}
variable {b : Books α α} {w : List α}

theorem level_zero : A.Level F 0 x ↔ F.Fin x ∧ A.stable x = true := Iff.rfl

theorem level_succ : A.Level F (n+1) x ↔ F.Fin x ∧ (A.stable x = true ∨
    ∃ b w, A.raise x = some (b,w) ∧ ∀ h, A.Calls b w h → A.Level F n h) := Iff.rfl

theorem Level.fin (v : A.Level F n x) : F.Fin x := by
  cases n with
  | zero => exact (level_zero.mp v).1
  | succ => exact (level_succ.mp v).1

theorem Level.stable (a : F.Fin x) (s : A.stable x = true) : A.Level F n x := by
  cases n with
  | zero => exact ⟨a,s⟩
  | succ => exact level_succ.mpr ⟨a,Or.inl s⟩

theorem Level.next (v : A.Level F n x) : A.Level F (n+1) x := by
  induction n generalizing x with
  | zero => exact Level.stable v.fin (level_zero.mp v).2
  | succ n ih =>
    obtain ⟨h,e⟩ := level_succ.mp v
    refine level_succ.mpr ⟨h,e.imp_right ?_⟩
    rintro ⟨u,t,p,r⟩
    exact ⟨u,t,p,fun _ m => ih (r _ m)⟩

theorem Level.up {m : ℕ} (v : A.Level F n x) (l : n ≤ m) : A.Level F m x := by
  induction l with
  | refl => exact v
  | step _ ih => exact ih.next

theorem Level.calls (v : A.Level F (n+1) x) (s : A.stable x = false)
    (p : A.raise x = some (b,w)) : ∀ h, A.Calls b w h → A.Level F n h := by
  obtain ⟨_,_,a,i⟩ := (level_succ.mp v).2.resolve_left (by simp [s])
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (a.symm.trans p))
  exact i

theorem Declines.level (a : A.Declines F.Fin) (v : F.Fin x) (u : A.budget x < n) :
    A.Level F n x := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    cases h : A.stable x with
    | true => exact Level.stable v h
    | false =>
      obtain ⟨b,w,p⟩ := a.raise _ v h
      refine level_succ.mpr ⟨v,.inr ⟨b,w,p,?_⟩⟩
      intro t k
      obtain ⟨i,j⟩ := a.drop _ v h _ _ p _ k
      exact ih i (lt_of_lt_of_le j (Nat.le_of_lt_succ u))

theorem Declines.levels (a : A.Declines F.Fin) (z : α) : F.Fin z ↔ ∃ k, A.Level F k z :=
  ⟨fun h => ⟨_,a.level h (Nat.lt_succ_self _)⟩,fun ⟨_,v⟩ => v.fin⟩

variable {N : Names α}

theorem RenameRaised.invariant (a : RenameRaised A F N) (t : A.Declines F.Fin)
    (s : ∀ x, F.real x → ∀ b w, A.raise x = some (b,w) → Uses F x b)
    (n : ℕ) : Invariant F N (A.Level F n) := by
  induction n with
  | zero =>
    intro x v k p y e j
    exact Level.stable j ((a.stable _ v.fin k p y e).symm.trans (level_zero.mp v).2)
  | succ n ih =>
    intro x v k p y e j
    have st := a.stable _ v.fin k p y e
    cases h : A.stable x with
    | true => exact Level.stable j (st.symm.trans h)
    | false =>
      obtain ⟨b,w,u⟩ := t.raise _ v.fin h
      obtain ⟨c,r,_,g⟩ := a.run _ v.fin k p _ e _ _ u
      have o := v.calls h u
      refine level_succ.mpr ⟨j,.inr ⟨_,_,r,?_⟩⟩
      rintro z (m|m)
      · obtain ⟨h',l,i⟩ := Table.memberRight (Table.map_iff.mp g) m
        have sub : F.q.support h' ⊆ F.q.support x :=
          fun _ q => (s _ v.fin.1 _ _ u _).mpr (.inr ⟨_,l,q⟩)
        exact ih _ (o _ (.inl l)) k (p.sub sub) _ i (t.drop _ j (st.symm.trans h) _ _ r _ (.inl m)).1
      exact o z (.inr m)
end R5Z.Cantor.Queries.LiftRun
