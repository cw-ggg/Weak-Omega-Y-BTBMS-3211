import R5ZFeeBarePair
/-! 整根游标等式下降到去两裸后的普通实串。首锚本身没有收费行。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {q r i d j x m : ℕ} {b H h : Addr}
    {M : Sheet α} {C : Cash α} {R : Receipts α}
local notation "booked" => book A M C

structure BareExit (R : Receipts α) (A : Table) (q d : ℕ) : Prop where
  query : earlier q (aboveBare R A (q+d)) =
    scan (amount (later q (aboveBare R A (q+d)))) [] (aboveBare R A q)
  needs : DueOld A q (q+d) ↔ amount (later q (aboveBare R A (q+d))) < amount (aboveBare R A q)
  closed : ¬ DueOld A q (q+d) → earlier q (aboveBare R A (q+d)) = []

theorem Anchors.noBare (s : Anchors A) (o : A.Ordered) (R : Receipts α) : aboveBare R A 2 = [] := by
  refine no_more R ?_
  rintro ⟨i,g,h,y⟩
  rcases s.early o y (Table.lt y) with rfl|rfl
  · exact h.not_ge first_lt.le
  exact lt_irrefl _ h

theorem Anchors.noDue (s : Anchors A) (o : A.Ordered) (a : A h 2 x) (l : secondRow < h) :
    ¬ DueOld A 2 x := by
  rintro ⟨m,H,p,b⟩
  have u := p.paid.1
  rcases s.early o u (Table.lt u) with rfl|rfl
  · exact (p.high s.second.bit).not_gt first_lt
  exact b (Table.lower a (Table.dest s.second.bit) l.le)

theorem Anchors.firstExit (s : Anchors A) (o : A.Ordered) (k : M.Siblings A) (c : Admissible A M C)
    (a : A h 2 (2+d)) (l : secondRow < h) : BareExit booked A 2 d := by
  have z := s.active o (.inl rfl) a l
  have b := later_named (ok:=(secondRow < ·)) (q:=2+d) s o k c z (fun ⦃_ _⦄ y w => y.trans_le w)
    (fun ⦃_⦄ y => y) (fun ⦃_ _⦄ _ u => Table.lt u)
  have clear : earlier 2 (aboveBare booked A (2+d)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    exact fun t w y => ((s.path_iff o z).mp (b t w).2).1.not_gt (of_decide_eq_true y)
  refine ⟨?_,iff_of_false (s.noDue o a l) ?_,fun _ => clear⟩
  · rw [s.noBare o,clear];rfl
  rw [s.noBare o];exact (nilLe _).not_gt

theorem PhysicalExit.bare (w : PhysicalExit booked A q d) (s : Anchors A) (o : A.Ordered)
    (k : M.Siblings A) (c : Admissible A M C) (t : Retained booked A)
    (v : publicAt A q) (a : A h q (q+d)) (l : secondRow < h) : BareExit booked A q d := by
  have z := s.active o v a l
  rcases v with rfl|v
  · exact s.firstExit o k c a l
  obtain ⟨r,i,_,_,p⟩ := s.bare o v k c
  obtain ⟨u,j,_,j0,e⟩ := s.bare o z k c
  have y := Table.lt v
  have ins : Inside A q (q+d) := .inr ⟨_,a⟩
  have late := j0.2 (s.supplied o z a l).1
  rw [Sheet.old_eq M (show ground.q < q by change 0 < q;omega) ins,
    Sheet.old_eq M (show secondRow.q < q by change 1 < q;omega) ins] at e
  have cost := e.late late (above_sorted t)
  have first := e.early late
  have query := w.query
  have due := w.needs
  rw [tailAt,first,face,cost,p.query] at query
  rw [face,cost,p.whole,(bare_strict _ _).lt_iff_lt] at due
  exact ⟨query,due,fun b => first.symm.trans (w.closed b)⟩
end
end R5Z.Fee
