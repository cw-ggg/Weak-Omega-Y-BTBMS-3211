import R5ZFeeActiveRoute
/-! 首败的原表出口只依靠返回段和紧后行，容许首败后任意续写。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest.Active
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n : ℕ} {h g H : Addr} {T : Symbol}
variable {y z L X : ℕ}
open OY.Projection OY.Physical
variable {α : Type} [LinearOrder α] [OrderBot α] {R : Receipts α} {b : Addr}

theorem Plain.over_rows (t : Plain R A x) (b : Addr) : laterCharge R A x (b < ·) =
    ((FeeStar.rows A x).filter (overRow b)).map (fun a => mark a.2 (pureFee 0)) := by
  obtain ⟨U,r⟩ := trace_exists (A.fits x) (b < ·) x
  have v := trace_rows r ((rows_asc A x).filter (overRow b)) (by
    intro a;rw [List.mem_filter,mem_rows,overRow,decide_eq_true_eq,and_comm])
  rw [t.more r,← v,List.map_map];rfl

theorem right_plain (o : A.Ordered) (f : First A q d j) (s : Flat A (q+d))
    (a : A g q (q+d)) (R : Receipts α) : Plain R A (q+d) := by
  by_cases due : DueOld A q (q+d)
  · obtain ⟨_,_,w,z⟩ := due
    have r := f.entry o w z
    exact s.end_plain R r.right r.old (.inr ⟨_,a⟩) (alive_both f o a).2
  obtain ⟨_,b,p⟩ := late_exists a
  have k : Taken A q b := by
    intro i h t
    obtain ⟨_,_,l,_⟩ := lastPaid t
    exact (cover_top f o p l).mpr (by by_contra w;exact due ⟨_,_,l,w⟩) t
  obtain ⟨_,t,_⟩ := over_late f o p k
  exact s.end_plain R (p.last (f.last o) k) (Table.lt p.paid.1) (.inl rfl) (.inr ⟨_,t⟩)

theorem simple_tail (t : Plain R A x) (u : Plain R A q) (r : A.Return q x) (p : PeakLate A q x v b) :
    tailAt R A q x = laterCharge R A q (b < ·) := by
  rw [tailAt,t.whole,u.over_rows,earlier,List.filter_map]
  apply congrArg (List.map _)
  letI : Std.Antisymm Asc := ⟨fun _ _ h e => (lt_asymm h e).elim⟩
  letI : Std.Irrefl Asc := ⟨fun _ => lt_irrefl _⟩
  apply ((rows_asc A x).filter _).eq_of_mem_iff ((rows_asc A q).filter _)
  intro a
  rw [List.mem_filter,List.mem_filter,mem_rows,mem_rows,overRow,decide_eq_true_eq]
  change Pays _ _ _ ∧ decide (a.2 < q) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨w,l⟩
    exact ⟨((paid_back r l).mp w).1,((paid_back r l).mp w).2 p.late p.paid.1⟩
  rintro ⟨w,l⟩
  have y := Table.lt w.1
  exact ⟨(paid_back r y).mpr ⟨w,fun ⦃_ _⦄ t h => (p.high t h).trans_lt l⟩,y⟩

theorem simple_exit (o : A.Ordered) (s : Flat A (q+d)) (f : First A q d j) (a : A g q (q+d))
    (R : Receipts α) : PhysicalExit R A q d := by
  have r := (Outer.over_root f.over).1
  have t := right_plain o f s a R
  have l := Table.lt a
  have u := s.plain R l
  obtain ⟨v,b,p⟩ := late_exists a
  have tail := simple_tail t u r p
  have no : ∀ ⦃m H⦄, LastPaid A q m H → 0 < H.deg → False :=
    fun ⦃_ _⦄ h z => z.ne (s l.le h.paid.1).symm
  by_cases due : DueOld A q (q+d)
  · obtain ⟨m,H,h,z⟩ := due
    have hi : b < H := lt_of_not_ge (fun k => z ((cover_top f o p h).mp (fun ⦃_ _⦄ w => (h.high w).trans k)))
    have low : b.q < q := (s.index le_rfl p.paid.1 (f.entry o h z).right.paid.1 hi.le).trans_lt
      (Table.lt (Table.root h.paid.1))
    have e : Physical.scan (face R A q (q+d)) [] (total R A q) = laterCharge R A q (b < ·) :=
      rest_eq s t p low l (fun ⦃_ _⦄ k _ => (r k).symm) (fun _ => True)
    have nz : laterCharge R A q (b < ·) ≠ [] := by
      rw [u.over_rows,ne_eq,List.map_eq_nil_iff]
      exact List.ne_nil_of_mem (a:=(H,m)) (List.mem_filter.mpr ⟨mem_rows.mpr h.paid,decide_eq_true hi⟩)
    exact ⟨tail.trans e.symm,iff_of_true ⟨_,_,h,z⟩ (lt_of_not_ge fun y => nz (e.symm.trans (scan_done y))),
      fun w => (w ⟨_,_,h,z⟩).elim,fun ⦃_ _⦄ p t => (no p t).elim⟩
  have k : Taken A q b := by
    intro i h t
    obtain ⟨_,_,w,_⟩ := lastPaid t
    exact (cover_top f o p w).mpr (by by_contra y;exact due ⟨_,_,w,y⟩) t
  have w := p.last (f.last o) k
  obtain ⟨_,v0,_⟩ := over_late f o p k
  have y := s le_rfl w.paid.1
  obtain ⟨empty,full⟩ := exact_cover (R:=R) w p.late _ (low_pay R w y)
  have b0 : amount (total R A q) ≤ face R A q (q+d) := by
    rw [full,low_true R w y (Table.lt p.paid.1) (.inl rfl) (.inr ⟨_,v0⟩)]
    have h0 : total R A q = ledger R.toSheet A q .sky := by
      by_cases z : ∃ i h, A h i q
      · obtain ⟨_,_,bit⟩ := z
        obtain ⟨_,_,h,_⟩ := lastPaid bit
        exact low_true R h (s l.le h.paid.1) (Table.lt h.paid.1) (.inl rfl) (alive_both f o a).1
      exact no_rows R z
    rw [h0];exact amount_old _ w p.late r (.inr ⟨_,a⟩) _
  exact ⟨empty.trans (scan_done b0).symm,iff_of_false due b0.not_gt,fun _ => empty,
    fun ⦃_ _⦄ p t => (no p t).elim⟩
end
end R5Z.Fee.Pieces.Forest.Active
