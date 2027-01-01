import R5ZFeePositiveScan
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
open OY OY.Projection OY.Physical OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d n i j r m v : ℕ} {h g H b : Addr}
variable {α : Type} [LinearOrder α] [OrderBot α] {R : Receipts α} {M : Sheet α} {C : Cash α}

theorem returned (o : A.Ordered) (f : FirstFrom A 2 q d j) (l : LastPaid A q m H)
    (n : ¬ A H q (q+d)) : LastPaid A (q+d) m H := by
  have p := Table.lt l.paid.1
  have r := (over_root f.over).1
  have z : uncovered A q (q+d) H := fun ⦃_ _⦄ k y => (f.last o).gap o (Table.dest l.paid.1) n k y
  refine ⟨(paid_back r p).mpr ⟨l.paid,z⟩,?_⟩
  intro i g a
  rcases lt_or_ge i q with t|t
  · exact l.high ((r t).mpr a)
  exact (z t a).le

theorem high_due (p : LastPaid A x m H) (t : 0 < H.deg) (c : Admissible A M C)
    (l : H < h) (b : A h x (x+1)) : (book A M C).owed x m H = [mark m (pureFee H.deg)] := by
  have k := (step_read c (compute A M C x H)).above p t l b
  rw [Receipts.owed,Advance.due,project,if_neg ((credit_pos _ _).trans k).not_ge,if_pos k]

theorem low_due (p : LastPaid A x m H) (a : SlotMax A (x+1) x g)
    (miss : g < H.tip x 0) (c : Continued A (x+1) g) (K : ℕ → Invoice) :
    (priceBook A K).owed x m H = [mark m (pureFee 0)] := by
  have u : A.BelowCol x (x+1) := ⟨_,a.bit⟩
  have v := (slotMax u).choose_spec
  have eq := le_antisymm (a.high v.bit) (v.high a.bit)
  apply Advance.due_low
  rw [priceBook,compute,Fee.step]
  simp only [dif_pos u,eq,close,if_pos c]
  exact below_bound (priceSheet A K) p.paid.1 ⟨u,fun ⦃_⦄ y => Nat.lt_succ_iff.mp y.left⟩
    (fun ⦃_⦄ y => (a.high y).trans_lt miss)

theorem paid (o : A.Ordered) (f : FirstFrom A 2 q d j) (a : A g q (q+d))
    (l : LastPaid A q m H) (t : 0 < H.deg) (n : ¬ A H q (q+d))
    (u : Absorbed R.toSheet A q (q+d) H)
    {b : Letter α} {D : List (Slot α)} (left : R.owed q m H = mark m b :: D)
    (k : ∀ s ∈ mark m b :: D, (ofLex s).1 < q) :
    PhysicalExit R A q d ↔ R.owed q m H = R.owed (q+d) m H := by
  refine ⟨fun e => (e.high l t n).same,fun e => ?_⟩
  have z := returned o f l n
  have b0 := query (R:=R) (over_root f.over).1 (.inr ⟨_,a⟩) u l z
    (by rw [Receipts.final,if_neg t.ne',left]) (by rw [Receipts.final,Receipts.final,if_neg t.ne',if_neg t.ne',e]) k
  have h : ExactExit R A q d m H := ⟨⟨_,_,left,b0.1⟩,e,b0.2⟩
  have due : DueOld A q (q+d) := ⟨_,_,l,n⟩
  refine ⟨b0.2,iff_of_true due (exact_less l t h),fun w => (w due).elim,?_⟩
  intro i g y _ _
  obtain ⟨rfl,rfl⟩ := l.unique y
  exact h

theorem public_absorbed (o : A.Ordered) (s : Anchors A) (l : 2 < q)
    (p : PeakLate A q x v publicRow) (M : Sheet α) (H : Addr) : Absorbed M A q x H := by
  intro a y e
  obtain ⟨u,t⟩ := List.mem_filter.mp y
  have w := (at_front.mp u).1.1
  have h := p.high (of_decide_eq_true t) w
  have e0 : a.1.q < q := by
    rcases lt_or_ge secondRow a.1 with k|k
    · rw [le_antisymm h (s.at_public o w k).1];exact l
    rcases s.low o w k with y|y <;> rw [y]
    · exact (show 0 < 2 by decide).trans l
    exact (show 1 < 2 by decide).trans l
  exact (e0.not_ge e).elim
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
