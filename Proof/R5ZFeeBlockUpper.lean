import R5ZFeeFirstBlock
/-! 实树最先同父字不高于该父原行的全额，允许末行付成多笔。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Fee
open OY OY.Projection OY.Physical OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {r i x : ℕ} {A : Table} {h : Addr}
    {X : List ℕ} {ok : Addr → Prop} {R : Receipts α} {L : List Addr}

structure Own (A : Table) (x r : ℕ) (ok : Addr → Prop) (L : List Addr) : Prop where
  sorted : L.Pairwise (· < ·)
  rows : ∀ b, b ∈ L ↔ ok b ∧ Pays (col A x) b r

theorem own_block (A : Table) (x r : ℕ) (b : Addr) :
    Own A x r (b < ·) ((block A r x).filter (fun h => decide (b < h))) := by
  refine ⟨(block_sorted _ _ _).filter _,fun a => ?_⟩
  rw [List.mem_filter,block_mem,decide_eq_true_eq,and_comm]

theorem Own.next (u : Own A x r ok L) (a : Head (col A x) ok x r h) :
    ∃ D, L = h::D ∧ Own A x r (fun g => ok g ∧ h < g) D := by
  obtain ⟨p,t⟩ := a.first (A.fits _) le_rfl
  have k := (u.rows h).mpr ⟨a.allow,p⟩
  cases L with
  | nil => contradiction
  | cons b D =>
    have l := (List.pairwise_cons.mp u.sorted).1
    have w := (u.rows b).mp List.mem_cons_self
    obtain rfl := (List.mem_cons.mp k).resolve_right (fun y => (l _ y).not_ge (t w.1 w.2))
    refine ⟨D,rfl,(List.pairwise_cons.mp u.sorted).2,fun g => ?_⟩
    constructor
    · intro m
      have z := (u.rows g).mp (List.mem_cons_of_mem _ m)
      exact ⟨⟨z.1,l _ m⟩,z.2⟩
    rintro ⟨⟨a,y⟩,t⟩
    exact (List.mem_cons.mp ((u.rows _).mpr ⟨a,t⟩)).resolve_left y.ne'

theorem block_upper (v : R.Siblings A) (k : R.ValidAt A x ok) (e : Trace (col A x) x ok X)
    (s : ∀ ⦃a b⦄, ok a → a ≤ b → ok b) (u : ∀ ⦃i h⦄, ok h → A h i x → i ≤ r)
    (w : Own A x r ok L) : (firstBlock r (R.paid A x ok X)).1 ≤
      reduce (L.map (chargedRow R.toSheet A x)) := by
  induction e generalizing L with
  | nil => exact nilLe _
  | @cons ok i h X a e ih =>
    have e' := Trace.cons a e
    have p := Receipts.priced v k (.inl rfl) e' (trace_limit e' (fun ⦃_ _⦄ _ b => Table.lt b)) s
    have first := p.starts (A.fits x) e'
    rcases (u a.allow a.bit).lt_or_eq with t|rfl
    · rw [first_earlier t first];exact nilLe _
    obtain ⟨D,rfl,own⟩ := w.next a
    rw [List.map_cons,reduce]
    by_cases n : X = []
    · subst X
      cases e with
      | nil z =>
        have a' : D = [] := List.eq_nil_iff_forall_not_mem.mpr (fun g b => by
          have y := (own.rows _).mp b
          exact z (Table.lt y.2.1) y.1 y.2.1)
        subst D
        have f := p.upper
        rw [gross_cons (A.fits x) a,gross,credit_nil] at f
        exact first_max first f
    have l : R.ValidAt A x (fun g => ok g ∧ h < g) := fun ⦃_ _⦄ p t => k p t.1
    have a0 : ∀ ⦃g b⦄, ok g ∧ h < g → g ≤ b → ok b ∧ h < b :=
      fun ⦃_ _⦄ t q => ⟨s t.1 q,t.2.trans_le q⟩
    have l0 := paid_leads v l e a0 (fun ⦃_ _⦄ t => u t.1)
    rw [Receipts.paid_step _ (head_pick (A.fits _) a) n]
    change (firstBlock i (credit [tag i (R.nominal A x i h)] _)).1 ≤ _
    rw [first_append l0]
    exact (credit_strict _).monotone (ih l a0 (fun ⦃_ _⦄ t => u t.1) own)
end
end R5Z.Fee
