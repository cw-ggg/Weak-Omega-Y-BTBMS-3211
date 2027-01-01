import R5ZFeeReceiptCopy
/-! 星号片以前的两列截点与空双裸。紧贴移动根的判别从紧后高孩子直接取得。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A B : Table} {q d f x m i n : ℕ} {H h g l : Addr}

theorem above_ground (v : A h q (q+1)) (s : ground < h) (L : Symbol) :
    entry q ground :: L < records A (q+1) := by
  obtain ⟨p,t,u⟩ := record_above v
  have r := sorted A (q+1)
  cases y : records A (q+1) with
  | nil => rw [y] at t;contradiction
  | cons a V =>
    rw [y] at t r
    have l := (List.mem_cons.mp t).elim Eq.le (fun z => ((List.pairwise_cons.mp r).1 _ z).le)
    have b : entry q ground < entry q h := Prod.Lex.lt_iff.mpr (.inr ⟨rfl,s⟩)
    exact List.Lex.rel (b.trans_le (u.trans l))

theorem test_end (v : A h f (f+1)) (s : ground < h) (m : ℕ) (H : Addr) :
    ¬ after A f < limit f m H := by
  rw [after_cons (Table.bound v),limit,List.cons_lt_cons_iff]
  have t : mirror f m H < records A (f+1) := above_ground v s _
  exact fun z => t.not_ge (z.elim le_of_lt (fun u => u.1.le))

theorem test_prev (v : A h (f+1) (f+2)) (s : ground < h) (m : ℕ) (H : Addr) :
    after A f < limit f m H ↔ records A (f+1) < mirror f m H := by
  have y := Table.bound v
  rw [after_cons (by omega : f+1 < A.n),limit,List.cons_lt_cons_iff,after_cons (show f+1+1 < A.n from y),List.cons_lt_cons_iff]
  have t := above_ground v s [entry m ground]
  exact ⟨fun h => h.resolve_right fun u => t.not_ge (u.2.elim le_of_lt (fun y => y.1.le)),Or.inl⟩

theorem test_two (v : f+2 < A.n) (m : ℕ) (H : Addr) : after A f < limit f m H ↔
    records A (f+1) < mirror f m H ∨ records A (f+1) = mirror f m H ∧ records A (f+2) < signal (f+1) m := by
  rw [after_cons (by omega : f+1 < A.n),limit,List.cons_lt_cons_iff,after_cons (show f+1+1 < A.n from v),List.cons_lt_cons_iff]
  simp only [List.not_lt_nil,and_false,or_false];rfl

theorem records_before (w : A.Same B n) (l : i < n) : records A i = records B i :=
  record_eq (fun ⦃_ _⦄ _ => w l)

theorem slot_before (w : A.Same B n) (l : i < n) (m : ℕ) (g : Addr) : SlotMax A i m g ↔ SlotMax B i m g := by
  exact ⟨fun v => ⟨(w l).mp v.bit,fun ⦃_⦄ t => v.high ((w l).mpr t)⟩,
    fun v => ⟨(w l).mpr v.bit,fun ⦃_⦄ t => v.high ((w l).mp t)⟩⟩

theorem isolated_before (w : A.Same B n) (l : f+3 < n) (m : ℕ) (g : Addr) : Isolated A f m g → Isolated B f m g := by
  intro v
  have y : f+2 < n := by omega
  refine ⟨?_,(slot_before w y _ _).mp v.body,(slot_before w y _ _).mp v.old,
    (slot_before w y _ _).mp v.dual,fun ⟨_,t⟩ => v.exit ⟨_,(w l).mpr t⟩,?_⟩
  · rw [← records_before w (by omega : f+1 < n)];exact v.copy
  rw [← records_before w l];exact v.last

theorem not_isolated (v : A h q (q+1)) (s : ground < h) (t : f ≤ q) (l : q ≤ f+2) (m : ℕ) (H : Addr) :
    ¬ Isolated A f m H := by
  intro k
  rcases (show q = f ∨ q = f+1 ∨ q = f+2 by omega) with rfl|rfl|rfl
  · exact s.not_ge ((mirror_low k.copy).high v)
  · exact s.not_ge (k.body.high v)
  exact k.exit ((show A.BelowCol (f+1) (f+2) from ⟨_,k.body.bit⟩).trans ⟨_,v⟩)
end
end R5Z.Fee.Pieces
