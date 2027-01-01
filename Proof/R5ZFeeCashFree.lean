import R5ZFeeSaturated
/-! 饱和原单的选择只影响输入的明细。所有普通结余和筛上实串与选择无关。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {r i x m q j d : ℕ} {A : Table}
    {h g b H : Addr} {R : Receipts α} {M : Sheet α} {C D : Cash α}
    {ok : Addr → Prop} {X : List ℕ}
local notation "L" => book A M C
local notation "V" => book A M D

def SameOwed (A : Table) (M : Sheet α) (C D : Cash α) (x : ℕ) :=
  ∀ ⦃m H⦄, LastPaid A x m H → 0 < H.deg →
    (book A M C).owed x m H = (book A M D).owed x m H

theorem SameOwed.paid (k : SameOwed A M C D x) (t : Trace (col A x) x ok X)
    (s : ∀ ⦃a b⦄, ok a → a ≤ b → ok b) : (L).paid A x ok X = (V).paid A x ok X := by
  induction t with
  | nil => rfl
  | @cons ok i h X a z ih =>
    have w := OY.Physical.head_pick (A.fits x) a
    by_cases y : X = []
    · subst X
      obtain ⟨g,f,_,p⟩ := trace_last (Trace.cons a z) s
      rw [Receipts.paid_last _ f,Receipts.paid_last _ f,Receipts.final,Receipts.final]
      split
      · rfl
      next y => exact k p (Nat.pos_of_ne_zero y)
    rw [Receipts.paid_step _ w y,Receipts.paid_step _ w y,ih (fun ⦃_ _⦄ t u => ⟨s t.1 u,t.2.trans_le u⟩)]
    rfl

theorem SameOwed.later (k : SameOwed A M C D x) (s : ∀ ⦃a b⦄, ok a → a ≤ b → ok b) :
    laterCharge L A x ok = laterCharge V A x ok :=
  k.paid (trace_exists (A.fits x) ok x).choose_spec s

theorem unsat_step (ih : ∀ ⦃x⦄, r < x → SameOwed A M C D x)
    (k : ∀ ⦃g⦄, LastPaid A (r+1) r g → 0 < g.deg → ¬ M.plus (r+1)) (H : Addr) :
    (L).atRow r H = (V).atRow r H := by
  rw [compute,compute,step,step]
  have turn : back L A r H = back V A r H := by
    rw [back,back]
    cases y : link A r H with
    | none => rfl
    | some x =>
      obtain ⟨t,v⟩ := (link_iff.mp y).1
      exact (ih (Table.lt v.atRoot.bit)).later (fun ⦃_ _⦄ t u => t.trans u)
  dsimp only
  split
  next y =>
    let g := (slotMax y).choose
    have h : SlotMax A (r+1) r g := (slotMax y).choose_spec
    have e : close C L A r H g = close D V A r H g := by
      rw [close,close]
      split
      · rw [(ih (Nat.lt_succ_self r)).later (ok:=(g < ·)) (fun ⦃_ _⦄ t v => t.trans_le v)]
        rfl
      next n =>
        split
        · rfl
        next z =>
          have l : LastPaid A (r+1) r g := ⟨direct_paid h.bit,
            fun ⦃_ _⦄ y => le_of_not_gt fun t => n ⟨_,_,t,y⟩⟩
          have a := k l (Nat.pos_of_ne_zero z)
          have u : ¬ (L).plus (r+1) := a
          have v : ¬ (V).plus (r+1) := a
          simp only [u,v,if_false,turn];rfl
    change Advance.mk _ (reduce (close C L A r H g).same) (close C L A r H g).older = _
    rw [e];rfl
  rfl

theorem same_owed (a : Admissible A M C) (b : Admissible A M D) (r : ℕ) : SameOwed A M C D r := by
  suffices ∀ n, A.n ≤ r+n → SameOwed A M C D r from this A.n (by omega)
  intro n
  induction n generalizing r with
  | zero =>
    intro e i H h
    exact ((Table.bound h.paid.1).not_ge e).elim
  | succ n ih =>
    intro e i H h t
    by_cases z : ∃ g, LastPaid A (r+1) r g ∧ 0 < g.deg ∧ M.plus (r+1)
    · obtain ⟨g,l,y,w⟩ := z
      rw [sat_due h t (step_read a (compute A M C r H)) l y w,
        sat_due h t (step_read b (compute A M D r H)) l y w]
    rw [Receipts.owed,Receipts.owed,unsat_step (C:=C) (D:=D) (M:=M) (A:=A) (r:=r)
      (fun ⦃_⦄ _ => ih _ (by omega)) (fun ⦃_⦄ p t y => z ⟨_,p,t,y⟩)];rfl

theorem same_total (a : Admissible A M C) (b : Admissible A M D) : total L A = total V A := by
  funext x
  exact (same_owed a b x).paid (parents_spec A x) (fun ⦃_ _⦄ _ _ => trivial)
end
end R5Z.Fee
