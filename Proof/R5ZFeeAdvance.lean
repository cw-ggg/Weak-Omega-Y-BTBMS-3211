import R5ZFeeSource
/-! 由真首付的累计和余槽作 (7.2) 的反投影。严格区分同父扣额与转往早父的后文。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Z.Fee
open OY OY.Projection OY.Physical
open OmegaY.Normalization.Scale
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {K J : α} {m d : ℕ}
    {P Q : List (Letter α)} {X D : List (Slot α)} {a : Letter α}

structure Advance (α : Type) where
  prior : List (Letter α)
  incoming : List (Letter α)
  later : List (Slot α)

namespace Advance
variable (b : Advance α)

def valid (K : α) (d : ℕ) := Shape K b.prior d b.incoming b.later

def due (K : α) (m d : ℕ) := project K b.prior d m b.incoming b.later

theorem due_ne (k : ⊥ < K) (s : b.valid K d) (m : ℕ) :
    Starts m (b.due K m d) := by
  have low : [mark m (pureFee 0)] ≤ b.due K m d := project_floor k s
  have high : b.due K m d ≤ [mark m (pureFee d)] := project_ceiling k s
  cases e : b.due K m d with
  | nil => rw [e] at low; exact ((List.nil_lt_cons _ _).not_ge low).elim
  | cons z Z =>
    rw [e] at low high
    have l : mark m (pureFee 0) ≤ z := (consLe.mp low).elim le_of_lt (fun t => t.1.le)
    have u : z ≤ mark m (pureFee d) := (consLe.mp high).elim le_of_lt (fun t => t.1.le)
    have t : m ≤ (ofLex z).1 := (Prod.Lex.le_iff.mp l).elim le_of_lt (fun a => a.1.le)
    have v : (ofLex z).1 ≤ m := (Prod.Lex.le_iff.mp u).elim le_of_lt (fun a => a.1.le)
    refine ⟨(ofLex z).2,Z,?_⟩
    rw [le_antisymm t v]
    rfl

theorem due_le (k : ⊥ < K) (s : b.valid K d) (m : ℕ) :
    b.due K m d ≤ [mark m (pureFee d)] := project_ceiling k s

theorem due_low (h : b.incoming ≤ b.prior) (K : α) (m d : ℕ) :
    b.due K m d = [mark m (pureFee 0)] := by rw [due,project,if_pos h]

theorem due_full (k : ⊥ < K) (s : b.valid K d)
    (h : credit b.prior [pureFee d] ≤ b.incoming) (m : ℕ) :
    b.due K m d = [mark m (pureFee d)] := by
  have l := (credit_pos b.prior (pureFee d)).trans_le h
  rw [due,project,if_neg l.not_ge]
  rcases h.eq_or_lt with t|t
  · rw [s.2.2 t.symm,← t,if_neg (lt_irrefl _),debit_credit,middle_pure k]
  rw [if_pos t]

theorem single (h : b.incoming = credit b.prior [a]) (e : a ≤ pureFee d)
    (k : ⊥ < K) (m : ℕ) : b.due K m d = cutTail K (mark m a :: b.later) := by
  have l := credit_pos b.prior a
  have u : [a] ≤ [pureFee d] := consLe.mpr (e.eq_or_lt.elim
    (fun p => .inr ⟨p,le_rfl⟩) Or.inl)
  rw [due,h,project,if_neg l.not_ge,if_neg ((credit_strict b.prior).monotone u).not_gt,
    debit_credit,middle_cons k (Or.inl rfl)]

end Advance

theorem pure_cut (k : ⊥ < K) (m d : ℕ) (X : List (Slot α)) :
    cutTail K (mark m (pureFee d) :: X) = mark m (pureFee d) :: cutTail K X := by
  have v : ¬ hit K (pureFee d) := k.not_ge
  simp [cutTail,bill,mark,up,v]

theorem early_fixed (e : Early K D) : cutTail K D = D := by
  simpa [cutTail] using cutTail_append e []

theorem Advance.fixed {b : Advance α} (k : ⊥ < K) (s : b.valid K d) (m : ℕ) :
    cutTail K (b.due K m d) = b.due K m d := by
  by_cases h : b.incoming ≤ b.prior
  · rw [b.due_low h,pure_cut k];rfl
  by_cases r : credit b.prior [pureFee d] ≤ b.incoming
  · rw [b.due_full k s r,pure_cut k];rfl
  have a := s.2.1 (lt_of_not_ge h) (lt_of_not_ge r).le
  rw [due,project,if_neg h,if_neg (lt_of_not_ge r).not_gt]
  cases e : debit b.prior b.incoming with
  | nil => rw [e] at a;exact False.elim a
  | cons y Y =>
    rw [e] at a
    rw [middle_cons k a,cutTail_compose k le_rfl]

structure Receipts (α : Type) [LinearOrder α] [OrderBot α] extends Sheet α where
  atRow : ℕ → Addr → Advance α

namespace Receipts
variable {A : Table} {x i q : ℕ} {h : Addr} (R : Receipts α)

def owed (x i : ℕ) (h : Addr) := (R.atRow x h).due (R.name x) i h.deg

def ValidAt (A : Table) (x : ℕ) (ok : Addr → Prop) :=
  ∀ ⦃i h⦄, Failure.LastPaid A x i h → ok h → 0 < h.deg →
    (R.atRow x h).valid (R.name x) h.deg

def final (A : Table) (x i : ℕ) (h : Addr) : List (Slot α) :=
  if h.deg = 0 then [mark i (R.settleLow A x h)] else R.owed x i h

end Receipts
end
end R5Z.Fee
