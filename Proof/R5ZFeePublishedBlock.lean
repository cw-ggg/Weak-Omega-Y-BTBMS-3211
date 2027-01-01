import R5ZFeeOwnBill
/-! 未满主点的公开首父段等于 Q₀。私段后若有实付，则以更早的父开头。 -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
namespace R5Z.Fee
open OY OY.Projection OY.Physical OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {r i x m q j d : ℕ} {A : Table}
    {h g b c H : Addr} {R : Receipts α} {M : Sheet α} {C : Cash α} {stop : ℕ → ℕ}
    {D : List (Slot α)}

omit [OrderBot α] in
theorem first_all (P : List (Letter α)) (u : D = [] ∨ ∃ i, i < r ∧ Starts i D) :
    firstBlock r (credit (P.map (mark r)) D) = (P,D) := by
  induction P with
  | nil =>
    rw [List.map_nil,nil_credit]
    rcases u with rfl|⟨_,t,y⟩
    · rfl
    exact first_earlier t y
  | cons a P ih =>
    rw [List.map_cons]
    cases D with
    | nil =>
      rw [credit_nil];change firstBlock r (tag r a :: _) = _;rw [first_tag]
      rw [credit_nil] at ih;rw [ih]
    | cons v D =>
      obtain ⟨i,t,a',T,e⟩ := u.resolve_left (by simp)
      have ne : ¬ mark r a < v := by
        rw [(List.cons.inj e).1];exact (show tag i a' < mark r a from Prod.Lex.lt_iff.mpr (.inl t)).not_gt
      rw [credit,if_neg ne];change firstBlock r (tag r a :: _) = _;rw [first_tag,ih]

local notation "booked" => book A M C

theorem later_early (p : LastPaid A r m H) (l : LastPaid A (r+1) r g)
    (w : 0 < g.deg) (n : ¬ M.plus (r+1)) (ret : Retained booked A)
    (v : M.Siblings A) (cap : Admissible A M C) :
    let D := ((booked).atRow r H).later
    D = [] ∨ ∃ i, i < r ∧ Starts i D := by
  dsimp only
  cases y : link A r H with
  | none => left;rw [book_back l w n,back,y];rfl
  | some x =>
    obtain ⟨_,s⟩ := (link_iff.mp y).1
    have h := s.ceiling p (Table.lt p.paid.1)
    obtain ⟨X,e⟩ := trace_exists (A.fits x) (H ≤ ·) x
    rw [back_paid ret l w n y e]
    cases X with
    | nil => exact .inl rfl
    | cons i X =>
      have k : (booked).ValidAt A x (H ≤ ·) := fun ⦃_ _⦄ p _ t =>
        (step_read cap (compute _ _ _ _ _)).valid p t v
      exact .inr ⟨_,trace_limit e (fun ⦃_ _⦄ t b => h.high b t) _ List.mem_cons_self,
        Receipts.starts v k (.inl rfl) e (trace_limit e (fun ⦃_ _⦄ _ b => Table.lt b))
          (fun ⦃_ _⦄ y z => y.trans z)⟩

theorem published_block (o : A.Ordered) (p : LastPaid A r m H) (t : 0 < H.deg)
    (a : Quiet A q r ground (initial H r)) (s : Band A H r g) (l : LastPaid A (r+1) r g)
    (w : 0 < g.deg) (n : ¬ M.plus (r+1)) (ret : Retained booked A)
    (v : M.Siblings A) (cap : Admissible A M C)
    (st : stop (r+1) = post A r H) (b : Addr) :
    firstBlock r (published booked A stop b (r+1)) =
      (lowPrior M A r H (aboveGate b),((booked).atRow r H).later) := by
  rw [post_pay o p t a s l w n ret st b]
  exact first_all _ (later_early p l w n ret v cap)
end
end R5Z.Fee
