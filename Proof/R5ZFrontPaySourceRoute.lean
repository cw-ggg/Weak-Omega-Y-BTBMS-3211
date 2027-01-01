import R5ZFrontPaySourceParents
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5ZFrontPaySource
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.OY.Projection R5Z.OY.Physical R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee R5Z.Outer
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed Positive
open R5ZFrontYReturn (Live Written)
open R5ZFrontRetreat
open OneY.Normalization (push)
variable {A : Table} {x q d m i j n : ℕ} {g h H : Addr} {σ : Atlas}

variable {b : Addr} {v : ℕ} {α : Type} [LinearOrder α] [OrderBot α] {M : Sheet α} {C : Cash α}
local notation "B" => book A M C

/-- The payer bound replaces global retention on all columns. -/
theorem separate (u : M.Siblings A) (cap : Fee.Admissible A M C)
    (p : PeakLate A q x v b) (k : LastPaid A x m H) (w : m < q) :
    tailAt B A q x = laterCharge B A x (b < ·) ∧
    ∃ i, Next (col A x) b i ∧ Physical.Starts i (tailAt B A q x) := by
  have hi := ceiling_of_paid k.paid w p.late p.paid.1
  have names : EarlierThan q (laterCharge B A x (b < ·)) :=
    paid_before (trace_exists (A.fits x) (b < ·) x).choose_spec (fun ⦃_ _⦄ l t => l.trans_le t)
      (fun ⦃_ _⦄ t y => lt_of_not_ge fun l => t.not_ge (p.high l y))
      (fun ⦃_ _⦄ => owed_before u cap)
  have strip {ok : Addr → Prop} {X : List ℕ} (t : Trace (col A x) x ok X) (l : ∀ ⦃h⦄, b < h → ok h)
      (r : ∀ ⦃h g⦄, ok h → h ≤ g → ok g) :
      earlier q ((B).paid A x ok X) = laterCharge B A x (b < ·) := by
    induction t with
    | nil e => exact (e (Table.lt k.paid.1) (l hi) k.paid.1).elim
    | @cons ok j h X f e ih =>
      rcases lt_or_ge j q with j0|j0
      · have ne : ¬ ok b := fun y => (j0.trans_le p.late).not_ge (f.last (Table.lt p.paid.1) y p.paid.1)
        have eq : ∀ ⦃g⦄, ok g ↔ b < g := fun ⦃_⦄ => ⟨fun y => lt_of_not_ge (ne ∘ r y),fun t => l t⟩
        obtain ⟨t0,e0⟩ := same_sieve B (Trace.cons f e) (ok':=(b < ·)) (fun ⦃g _⦄ _ => @eq g)
        rw [e0,←later_charge _ t0]
        exact List.filter_eq_self.mpr (fun _ t => decide_eq_true (names _ t))
      have le := p.high j0 f.bit
      have nz : X ≠ [] := by
        rintro rfl
        cases e with
        | nil a' => exact a' (Table.lt k.paid.1) ⟨l hi,le.trans_lt hi⟩ k.paid.1
      rw [Receipts.paid_step _ (head_pick (A.fits x) f) nz]
      exact (skip_late j0 ((B).nominal A x j h) _).trans
        (ih (fun ⦃_⦄ y => ⟨l y,le.trans_lt y⟩) (fun ⦃_ _⦄ y t => ⟨r y.1 t,y.2.trans_le t⟩))
  have t : tailAt B A q x = laterCharge B A x (b < ·) :=
    strip (parents_spec _ _) (fun ⦃_⦄ _ => trivial) (fun ⦃_ _⦄ _ _ => trivial)
  refine ⟨t,?_⟩
  obtain ⟨X,y⟩ := trace_exists (A.fits x) (b < ·) x
  rw [t,later_charge _ y]
  cases X with
  | nil => cases y with | nil e => exact (e (Table.lt k.paid.1) hi k.paid.1).elim
  | cons i X =>
    have ok : (B).ValidAt A x (b < ·) := fun ⦃_ _⦄ h _ a =>
      (step_read cap (compute _ _ _ _ _)).valid h a u
    refine ⟨_,?_,Receipts.starts (R:=B) u ok (.inl rfl) y
      (trace_limit y (fun ⦃_ _⦄ _ c => Table.lt c)) (fun ⦃_ _⦄ r l => r.trans_le l)⟩
    cases y with
    | cons f _ => exact ⟨⟨_,f.allow,f.bit⟩,fun ⦃_ _⦄ h g => f.last (Table.lt g) h g⟩

omit [OrderBot α] in
/-- Changing just the amount on the first outstanding payer leaves the identity
    of the first payer of the credited list unchanged. -/
theorem same_start {U V : List (Slot α)} (P : List (Slot α)) (l : Physical.Starts m U)
    (r : Physical.Starts m V) (h : Physical.Starts i (credit P U)) : Physical.Starts i (credit P V) := by
  obtain ⟨a,D,rfl⟩ := l
  obtain ⟨c,E,rfl⟩ := r
  obtain ⟨b,F,h⟩ := h
  cases P with
  | nil =>
    rw [nil_credit] at h ⊢
    have e : m = i := congrArg (fun t : Slot α => (ofLex t).1) (List.cons.inj h).1
    subst i;exact ⟨_,_,rfl⟩
  | cons p P =>
    obtain ⟨⟨j,z⟩,rfl⟩ := toLex.surjective p
    rw [credit] at h ⊢
    have bound {x y : Slot α} (l : x ≤ y) : (ofLex x).1 ≤ (ofLex y).1 :=
      (Prod.Lex.le_iff.mp l).elim le_of_lt (fun w => w.1.le)
    split at h <;> rename_i t <;>
      have e := congrArg (fun u : Slot α => (ofLex u).1) (List.cons.inj h).1
    · change m = i at e
      subst i
      split
      · exact ⟨_,_,rfl⟩
      next v =>
        have y : j = m := le_antisymm (bound t.le) (bound (le_of_not_gt v))
        subst j;exact ⟨_,_,rfl⟩
    change j = i at e
    subst i
    split
    next v =>
      have y : j = m := le_antisymm (bound v.le) (bound (le_of_not_gt t))
      subst j;exact ⟨_,_,rfl⟩
    exact ⟨_,_,rfl⟩

/-- The only active vertex is the actual late payer q. No hypothesis on the
    first failure, the entire ledger, private regions or equality of debts. -/
theorem direct_route (u : M.Siblings A) (cap : Fee.Admissible A M C)
    (t : A.Return q x) (p : PeakLate A q x q b)
    (l : LastPaid A q m H) (r : LastPaid A x m H) (k : 0 < H.deg)
    (v : Absorbed M A q x H) (dir : (B).owed x m H ≤ (B).owed q m H) : Route B A q x := by
  have old := Table.lt l.paid.1
  have left : Physical.Starts m ((B).owed q m H) := Advance.due_ne _ ((B).pos _)
    ((step_read cap (compute _ _ _ _ _)).valid l k u) m
  have right : Physical.Starts m ((B).owed x m H) := Advance.due_ne _ ((B).pos _)
    ((step_read cap (compute _ _ _ _ _)).valid r k u) m
  obtain ⟨c,D,f⟩ := left
  have early := owed_before u cap r k
  obtain ⟨_,P,h,e⟩ := balance (R:=B) (a:=c) (D:=D) t (.inr ⟨_,p.paid.1⟩) v l r
    (by rw [Receipts.final,if_neg k.ne',f];rfl) (by
      rw [Receipts.final,if_neg k.ne'];exact fun i y => (early i y).trans_le old)
  rw [Receipts.final,if_neg k.ne'] at h e
  obtain ⟨eq,i,n,start⟩ := separate u cap p r old
  refine ⟨q,b,i,(· = q),p,n,?_,q,.refl,⟨rfl,?_⟩,?_⟩
  · intro x i j t;exact (j.1.ne' t.1).elim
  · rw [e] at start
    change Physical.Starts i (Physical.scan _ [] _)
    rw [h];exact same_start P right ⟨c,D,f⟩ start
  change _ ≤ Physical.scan _ [] _
  rw [←eq,e,h];exact (credit_strict _).monotone dir

/-- Physical alternatives giving a route. The old root may have any positive
    final degree. The low case allows a nontrivial split on the old side. -/
theorem route (s : Anchors A) (o : A.Ordered) (ord : TreeOrder A)
    (pub : A publicRow 2 q) (t : LastReturn A q x) (p : PeakLate A q x q publicRow)
    (l : LastPaid A q m H) (k : 0 < H.deg) (σ : Atlas)
    (y : (∃ h, H < h ∧ A h q (q+1)) ∨
      (Miss A x H)) :
    Route (priceBook A (Relative.cost σ A)) A q x := by
  have j := Table.lt l.paid.1
  have hi := s.positive o l.paid.1 k
  have u := hi.2.trans_lt j
  have r : LastPaid A x m H := by
    have gt := (l.high pub).lt_of_ne (fun e => by rw [←e] at k;exact (lt_irrefl 0 k))
    refine ⟨(paid_back t.eq.symm j).mpr ⟨l.paid,fun ⦃_ _⦄ a b => (p.high a b).trans_lt gt⟩,?_⟩
    intro i b f
    rcases lt_or_ge i q with w|w
    · exact l.high ((t.eq w).mp f)
    exact ((p.high w f).trans_lt gt).le
  have ec := (closed_iff o).mpr ord
  have rt := regular s o ec
  have sib := twin_siblings o (quote_at_source s o rt σ).accepted (Boundary.twins s o rt ec σ)
  apply direct_route sib (empty_ok _ _) t.eq.symm p l r k (public_absorbed o s u p _ _)
  let R := priceBook A (Relative.cost σ A)
  rcases y with ⟨h,e,y⟩|miss
  · have b : R.owed q m H = [mark m (pureFee H.deg)] := high_due l k (empty_ok _ _) e y
    change R.owed x m H ≤ R.owed q m H
    rw [b]
    exact Advance.due_le _ (R.pos _) ((step_read (empty_ok _ _) (compute _ _ _ _ _)).valid r k sib) _
  have low : R.owed x m H = [mark m (pureFee 0)] := Advance.due_low _
    ((step_read (empty_ok _ _) (compute _ _ _ _ _)).below r sib miss) _ _ _
  change R.owed x m H ≤ R.owed q m H
  rw [low]
  exact project_floor (R.pos _) ((step_read (empty_ok _ _) (compute _ _ _ _ _)).valid l k sib)

end R5ZFrontPaySource
