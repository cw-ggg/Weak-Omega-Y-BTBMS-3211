import R5ZFeeCompute
/-! 首件留存只用未到本名的单笔与下一原件相邻比较。换到更早父时此检查自动。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale
open Failure
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {H h g : Addr}
  {r m q j d x : ℕ} {R : Receipts α} {M : Sheet α} {C : Cash α}
  {a b : Slot α} {D : List (Slot α)} {K : α} {u : Advance α}

theorem cut_head (b : Slot α) (D : List (Slot α)) (K : α) :
    ∃ X, cutTail K (b::D) = bill K b :: X := by rw [cutTail];exact ⟨_,rfl⟩

omit [OrderBot α] in
theorem desc_cons (e : Desc (b::D)) (l : b ≤ a) : Desc (a::b::D) :=
  List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr ⟨l,fun _ t => (e.le t).trans l⟩,e⟩

theorem cut_desc (K : α) (t : Desc D) : Desc (cutTail K D) := by
  induction D with
  | nil => exact .nil
  | cons a D ih =>
    have y := ih t.tail
    rw [cutTail]
    split
    · simp [Desc]
    next z =>
      have e : bill K a = a := by simp [bill,mark,up,z]
      rw [e]
      cases D with
      | nil => simp [cutTail,Desc]
      | cons b D =>
        obtain ⟨X,c⟩ := cut_head b D K
        rw [c] at y ⊢
        exact desc_cons y (Bill.gap z (t.le List.mem_cons_self))

/-- 只在结余选择单件且还要向后走的地方查相邻两个字。 -/
def Keeps (u : Advance α) (K : α) (d m : ℕ) :=
  ∀ ⦃a b D⦄, u.prior < u.incoming → u.incoming ≤ credit u.prior [pureFee d] →
    debit u.prior u.incoming = [a] → ¬ hit K a → u.later = b::D → b ≤ mark m a

theorem keep_early (h : ∀ ⦃b D⦄, u.later = b::D → (ofLex b).1 < m) : Keeps u K d m := by
  intro a b D _ _ _ _ e
  exact Prod.Lex.le_iff.mpr (.inl (h e))

theorem Keeps.due (k : Keeps u K d m) (t : Desc u.later) : Desc (u.due K m d) := by
  rw [Advance.due,project]
  split
  · simp [Desc]
  next n =>
    split
    · simp [Desc]
    next f =>
      cases y : debit u.prior u.incoming with
      | nil => exact .nil
      | cons a V =>
        rw [Projection.middle]
        split
        next h =>
          obtain ⟨rfl,w⟩ := h
          have b := cut_desc K t
          cases e : u.later with
          | nil => simp [cutTail,Desc]
          | cons v D =>
            obtain ⟨W,c⟩ := cut_head v D K
            rw [e,c] at b
            rw [c]
            exact desc_cons b (Bill.gap (show ¬ hit K (ofLex (mark m a)).2 from w)
              (k (lt_of_not_ge n) (le_of_not_gt f) y w e))
        simp [Desc]

theorem paid_desc {ok : Addr → Prop} {X : List ℕ}
    (v : Trace (col A x) x ok X) (s : ∀ ⦃h g⦄, ok h → h ≤ g → ok g)
    (t : ∀ ⦃i H⦄, LastPaid A x i H → 0 < H.deg → Desc (R.owed x i H)) :
    Desc (R.paid A x ok X) := by
  induction X generalizing ok with
  | nil => exact .nil
  | cons i X ih =>
    by_cases b : X = []
    · subst X
      obtain ⟨h,u,_,p⟩ := trace_last v s
      rw [Receipts.paid_last _ u,Receipts.final]
      split
      · simp [Desc]
      next z => exact t p (Nat.pos_of_ne_zero z)
    cases v with
    | cons a z =>
      rw [Receipts.paid_step _ (OY.Physical.head_pick (A.fits _) a) b]
      exact credit_desc (by simp [Desc]) (ih z (fun ⦃_ _⦄ y l => ⟨s y.1 l,y.2.trans_le l⟩))

def Retained (R : Receipts α) (A : Table) :=
  ∀ ⦃x i H⦄, LastPaid A x i H → 0 < H.deg → Keeps (R.atRow x H) (R.name x) H.deg i

theorem later_desc {ok : Addr → Prop} (s : ∀ ⦃h g⦄, ok h → h ≤ g → ok g)
    (k : Retained (book A M C) A) : Desc (laterCharge (book A M C) A x ok) := by
  suffices ∀ n, A.n ≤ x+n → Desc (laterCharge (book A M C) A x ok) from this A.n (by omega)
  intro n
  induction n generalizing x ok with
  | zero =>
    intro l
    apply paid_desc (trace_exists (A.fits x) ok x).choose_spec s
    intro i H p _
    exact (l.not_gt (Table.bound p.paid.1)).elim
  | succ n ih =>
    intro l
    apply paid_desc (trace_exists (A.fits x) ok x).choose_spec s
    intro i H p t
    refine (k p t).due ?_
    rw [compute,step]
    dsimp only
    split
    · simp only [close]
      split
      · exact ih (fun ⦃_ _⦄ u b => u.trans_le b) (by omega)
      split
      · exact .nil
      split <;> exact reduce_desc _
    exact .nil

theorem paid_fixed {ok : Addr → Prop} {X : List ℕ} (v : Trace (col A x) x ok X)
    (s : ∀ ⦃h g⦄, ok h → h ≤ g → ok g) (k : Retained (book A M C) A) :
    reduce (laterCharge (book A M C) A x ok) = (book A M C).paid A x ok X := by
  rw [reduce_fixed (later_desc s k),later_charge _ v]
end
end R5Z.Fee
