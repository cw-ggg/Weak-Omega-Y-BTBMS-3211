import R5ZFeeCompare
/-! 同形私段的第一低接直接导出转交，首败自身用严格格，不要求它再有后位。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure
noncomputable section
variable {A B : Table} {q r d j x i m : ℕ} {H h g : Addr} {α : Type} [LinearOrder α] [OrderBot α]
  {M : Sheet α} {C : Cash α} {X : List ℕ}

theorem back_paid (k : Retained (book A M C) A) (a : LastPaid A (r+1) r g)
    (b : 0 < g.deg) (n : ¬ M.plus (r+1)) (y : link A r H = some x) (w : Trace (col A x) x (H ≤ ·) X) :
    ((book A M C).atRow r H).later = (book A M C).paid A x (H ≤ ·) X := by
  rw [book_back a b n,back,y];exact paid_fixed w (fun ⦃_ _⦄ u z => u.trans z) k

theorem reopen (v : First A q d j) (o : A.Ordered) (k : Retained (book A M C) A)
    (p : Couple (book A M C) A q d j r m H g) (n : ¬ M.plus (r+1))
    (l : Quiet A q r ground (initial H r)) (u : Quiet A (q+d) (r+d) ground (initial H (r+d)))
    (e : (sections A r H).map (moveWord q d) = sections A (r+d) H) (w : Forecast A B q d j) :
    Connect (book A M C) A B q d r H := by
  cases y : link A r H with
  | none => left;rw [book_back p.endL p.level n,back,y];rfl
  | some x =>
    obtain ⟨s,a,b,t⟩ := same_link v o p.entry p.next p.pos l u e w y
    right
    refine ⟨x,ground,[],[],[],[],a,by rw [ground_fixed p.entry];exact b,?_,?_,?_⟩
    · intro i _ z _ _ _
      exact w.pre (Nat.add_lt_add_right (z.trans_le s) _)
    · exact fun _ h => (back_paid k p.endL p.level n y h).trans (by simp [returnLow])
    intro _ h
    exact ⟨(back_paid k p.endR (by rw [Addr.deg_map];exact p.level) p.openR.1 t h).trans
      (by simp [returnLow]),fun _ => rfl⟩
end
end R5Z.Fee
