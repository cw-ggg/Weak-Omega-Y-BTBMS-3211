import R5ZFeeLowCredit
/-! 真实首父段在一件同父预收下的递推，以及单笔最高额约束。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Fee
open OY OY.Projection OY.Physical OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] {D : List (Slot α)} {a : Letter α} {r i x : ℕ}
    {A : Table} {h : Addr} {X : List ℕ} {ok : Addr → Prop}

def Leads (r : ℕ) (D : List (Slot α)) := D = [] ∨ ∃ i, i ≤ r ∧ Starts i D

omit [LinearOrder α] in
theorem first_earlier (t : i < r) (s : Starts i D) : firstBlock r D = ([],D) := by
  obtain ⟨a,T,rfl⟩ := s
  simp [firstBlock,tag,t.ne]

omit [LinearOrder α] in
theorem first_tag (r : ℕ) (a : Letter α) (D : List (Slot α)) :
    firstBlock r (tag r a::D) = (a::(firstBlock r D).1,(firstBlock r D).2) := by
  simp [firstBlock,tag]

theorem first_append (s : Leads r D) (a : Letter α) :
    firstBlock r (credit [tag r a] D) = (credit [a] (firstBlock r D).1,(firstBlock r D).2) := by
  rcases s with rfl|⟨i,k,t⟩
  · rw [credit_nil,first_tag];rfl
  obtain ⟨b,T,rfl⟩ := t
  rcases k.lt_or_eq with z|rfl
  · have f : ¬ tag r a < tag i b := (show tag i b < tag r a from Prod.Lex.lt_iff.mpr (.inl z)).not_gt
    rw [credit,if_neg f,nil_credit,first_tag,first_earlier z (show Starts i (tag i b::T) from ⟨_,_,rfl⟩)];rfl
  rw [first_tag]
  have cmp : tag i a < tag i b ↔ a < b := (mark_strict i).lt_iff_lt
  by_cases l : a < b <;> simp only [credit,cmp,l,if_true,if_false,first_tag]

theorem first_max (s : Starts r D) (t : D ≤ [tag r a]) : (firstBlock r D).1 ≤ [a] := by
  obtain ⟨b,T,rfl⟩ := s
  rw [first_tag]
  rcases consLe.mp t with z|⟨e,y⟩
  · exact le_of_lt (List.Lex.rel ((mark_strict _).lt_iff_lt.mp z))
  obtain rfl := (mark_strict _).injective e
  obtain rfl := le_antisymm y (nilLe _)
  exact le_rfl

variable [OrderBot α] {R : Receipts α}

theorem paid_leads (v : R.Siblings A) (k : R.ValidAt A x ok) (e : Trace (col A x) x ok X)
    (s : ∀ ⦃a b⦄, ok a → a ≤ b → ok b) (u : ∀ ⦃i h⦄, ok h → A h i x → i ≤ r) :
    Leads r (R.paid A x ok X) := by
  cases X with
  | nil => exact .inl rfl
  | cons i X =>
    have a := Receipts.starts v k (.inl rfl) e (trace_limit e (fun ⦃_ _⦄ _ b => Table.lt b)) s
    cases e with
    | cons h _ => exact .inr ⟨i,u h.allow h.bit,a⟩

end
end R5Z.Fee
