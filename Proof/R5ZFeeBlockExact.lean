import R5ZFeeBlockUpper
/-! 同父段恰到低位时，直接在计价的真实整列切段。右边不再向该父收费。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Fee
open Classical OY OY.Projection OY.Physical OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {r i x : ℕ} {A : Table} {h g : Addr}
    {X : List ℕ} {ok : Addr → Prop} {R : Receipts α} {M : Sheet α} {L : List Addr}

theorem hand_head (M : Sheet α) (n : ¬ LastPaid A x r h) :
    hand M A x r (h::L) = credit [M.nominal A x r h] (hand M A x r L) := by
  rw [hand,cashAt,account,List.map_cons,List.flatMap_cons,posted,if_neg n];rfl

theorem hand_low (M : Sheet α) (k : LastPaid A x r h) (z : h.deg = 0) :
    hand M A x r [h] = [M.settleLow A x h] := by
  rw [hand,cashAt,account,List.map_cons,List.flatMap_cons,posted,if_pos k,if_pos z];rfl

theorem final_block (v : R.Siblings A) (k : R.ValidAt A x ok) (a : Head (col A x) ok x r g)
    (e : Trace (col A x) x (fun b => ok b ∧ g < b) X) (s : ∀ ⦃a b⦄, ok a → a ≤ b → ok b)
    (w : SlotMax A x r g) (z : g.deg = 0) :
    firstBlock r (R.paid A x ok (r::X)) = (hand R.toSheet A x r [g],laterCharge R A x (g < ·)) := by
  obtain ⟨y,b⟩ := same_sieve R e (ok':=(g < ·))
    (fun ⦃_ _⦄ _ => ⟨And.right,fun t => ⟨s a.allow t.le,t⟩⟩)
  rw [later_charge _ y,← b]
  cases X with
  | nil =>
    obtain ⟨h,p,_,t⟩ := trace_last (Trace.cons a e) s
    obtain rfl := Option.some.inj (p.symm.trans (head_pick (A.fits _) a))
    rw [Receipts.paid_last _ p,Receipts.final,if_pos z,hand_low _ t z]
    exact first_tag _ _ []
  | cons i X =>
    have t : i < r := by
      cases e with
      | cons u _ =>
        exact (a.last u.lt u.allow.1 u.bit).lt_of_ne (by rintro rfl;exact u.allow.2.not_ge (w.high u.bit))
    have n : ¬ LastPaid A x r g := by
      cases e with | cons u _ => exact fun p => u.allow.2.not_ge (p.high u.bit)
    have l : R.ValidAt A x (fun h => ok h ∧ g < h) := fun ⦃_ _⦄ p u => k p u.1
    have u := Receipts.starts v l (.inl rfl) e (trace_limit e (fun ⦃_ _⦄ _ z => Table.lt z))
      (fun ⦃_ _⦄ a b => ⟨s a.1 b,a.2.trans_le b⟩)
    rw [Receipts.paid_step _ (head_pick (A.fits _) a) (by simp),hand_head _ n]
    change firstBlock r (credit [tag r _] _) = _
    rw [first_append (.inr ⟨_,t.le,u⟩),first_earlier t u];rfl

theorem block_exact (v : R.Siblings A) (k : R.ValidAt A x ok) (e : Trace (col A x) x ok X)
    (s : ∀ ⦃a b⦄, ok a → a ≤ b → ok b) (u : ∀ ⦃i h⦄, ok h → A h i x → i ≤ r)
    (c : Own A x r ok L) (w : SlotMax A x r g) (z : g.deg = 0) (b : ok g) :
    firstBlock r (R.paid A x ok X) = (hand R.toSheet A x r L,laterCharge R A x (g < ·)) := by
  induction e generalizing L with
  | nil n => exact (n (Table.lt w.bit) b w.bit).elim
  | @cons ok i h X a e ih =>
    have eq := le_antisymm (u a.allow a.bit) (a.last (Table.lt w.bit) b w.bit)
    subst i
    obtain ⟨D,rfl,own⟩ := c.next a
    rcases (w.high a.bit).eq_or_lt with t|t
    · subst h
      have j : D = [] := List.eq_nil_iff_forall_not_mem.mpr (fun h m => by
        have p := (own.rows _).mp m;exact p.1.2.not_ge (w.high p.2.1))
      subst D
      exact final_block v k a e s w z
    have y : X ≠ [] := by
      intro n;subst X;cases e with | nil h => exact h (Table.lt w.bit) ⟨b,t⟩ w.bit
    have l : R.ValidAt A x (fun g => ok g ∧ h < g) := fun ⦃_ _⦄ p t => k p t.1
    have a0 : ∀ ⦃g b⦄, ok g ∧ h < g → g ≤ b → ok b ∧ h < b :=
      fun ⦃_ _⦄ t q => ⟨s t.1 q,t.2.trans_le q⟩
    have l0 := paid_leads v l e a0 (fun ⦃_ _⦄ t => u t.1)
    have n : ¬ LastPaid A x r h := fun v => t.not_ge (v.high w.bit)
    rw [Receipts.paid_step _ (head_pick (A.fits _) a) y,hand_head _ n]
    change firstBlock r (credit [tag r _] _) = _
    rw [first_append l0,ih l a0 (fun ⦃_ _⦄ t => u t.1) own ⟨b,t⟩]
end
end R5Z.Fee
