import R5ZFeeTerminal
/-! 最后晚父之后的早账恰为在真实末地址严格以上的一次整列回复。 -/
set_option autoImplicit false
set_option maxHeartbeats 1950000
namespace R5Z.Fee
open OY OY.Physical OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] {A : Table} {b g H : Addr}
    {x q v m i : ℕ} {D : List (Token α)}

theorem skip_late (k : q ≤ i) (a : α) (D : List (Token α)) :
    earlier q (credit [tag i a] D) = earlier q D := by
  cases D with
  | nil => simp [credit,earlier,tag,k.not_gt]
  | cons z D => rw [credit];split;rfl;simp [nil_credit,earlier,tag,k.not_gt]

variable [OrderBot α] {M : Sheet α} {R : Receipts α} {C : Cash α} {ok : Addr → Prop} {X : List ℕ}

local notation "booked" => book A M C

theorem strip_late (p : PeakLate A q x v b) (k : LastPaid A x m H) (w : m < q)
    (d : Retained booked A) (s : M.Siblings A) (y : Admissible A M C)
    (t : Trace (col A x) x ok X) (l : ∀ ⦃h⦄, b < h → ok h)
    (u : ∀ ⦃h g⦄, ok h → h ≤ g → ok g) :
    earlier q ((booked).paid A x ok X) = laterCharge booked A x (b < ·) := by
  have hi := ceiling_of_paid k.paid w p.late p.paid.1
  induction t with
  | nil e => exact (e (Table.lt k.paid.1) (l hi) k.paid.1).elim
  | @cons ok j h X a e ih =>
    rcases lt_or_ge j q with j0|j0
    · have ne : ¬ ok b := fun r => (j0.trans_le p.late).not_ge (a.last (Table.lt p.paid.1) r p.paid.1)
      have e' : ∀ ⦃g⦄, ok g ↔ b < g := fun ⦃g⦄ => ⟨fun h => lt_of_not_ge (ne ∘ u h),fun t => l t⟩
      have t' := Trace.cons a e
      obtain ⟨t0,e0⟩ := same_sieve booked t' (ok':=(b < ·)) (fun ⦃g _⦄ _ => @e' g)
      rw [later_charge _ t0,← e0]
      have dj := paid_desc t' u (fun ⦃_ _⦄ p => owed_desc d p)
      have ok0 : (booked).ValidAt A x ok := fun ⦃_ _⦄ h _ a =>
        (step_read y (compute A M C _ _)).valid h a s
      have z := Receipts.starts (R:=booked) s ok0 (.inl rfl) t'
        (trace_limit t' (fun ⦃_ _⦄ _ b => Table.lt b)) u
      exact List.filter_eq_self.mpr (fun _ a => decide_eq_true (desc_from_head dj z j0 _ a))
    have le := p.high j0 a.bit
    have nz : X ≠ [] := by
      intro r
      subst X
      cases e with
      | nil a' => exact a' (Table.lt k.paid.1) ⟨l hi,le.trans_lt hi⟩ k.paid.1
    rw [Receipts.paid_step _ (head_pick (A.fits x) a) nz]
    exact (skip_late j0 ((booked).nominal A x j h) _).trans (by
      exact ih (fun ⦃_⦄ z => ⟨l z,le.trans_lt z⟩) (fun ⦃_ _⦄ r z => ⟨u r.1 z,r.2.trans_le z⟩))

theorem after_late (p : PeakLate A q x v b) (k : LastPaid A x m H) (w : m < q)
    (d : Retained booked A) (s : M.Siblings A) (y : Admissible A M C) :
    tailAt booked A q x = laterCharge booked A x (b < ·) ∧
    ∃ i, Next (col A x) b i ∧ Starts i (tailAt booked A q x) := by
  have z := strip_late p k w d s y (parents_spec A x) (fun ⦃_⦄ _ => trivial) (fun ⦃_ _⦄ _ _ => trivial)
  refine ⟨z,?_⟩
  rw [show tailAt booked A q x = _ from z]
  obtain ⟨X,t⟩ := trace_exists (A.fits x) (b < ·) x
  have hi := ceiling_of_paid k.paid w p.late p.paid.1
  rw [later_charge _ t]
  cases X with
  | nil => cases t with | nil e => exact (e (Table.lt k.paid.1) hi k.paid.1).elim
  | cons i X =>
    have ok : (booked).ValidAt A x (b < ·) := fun ⦃_ _⦄ h _ a =>
      (step_read y (compute A M C _ _)).valid h a s
    refine ⟨_,?_,Receipts.starts (R:=booked) s ok (.inl rfl) t
      (trace_limit t (fun ⦃_ _⦄ _ b => Table.lt b)) (fun ⦃_ _⦄ r l => r.trans_le l)⟩
    cases t with
    | cons a _ => exact ⟨⟨_,a.allow,a.bit⟩,fun ⦃_ _⦄ h g => a.last (Table.lt g) h g⟩
end
end R5Z.Fee
