import R5ZFeePositiveRank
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
variable (o : A.Ordered) (s : Anchors A) (f : FirstFrom A 2 q d j) (z : A publicRow 2 q)
  (a : A g q (q+d)) (u : secondRow < g) (l : LastPaid A q m H) (t : 0 < H.deg)
  (miss : ¬ A H q (q+d)) (σ : Atlas) (rt : Returns A)
  (sib : (priceSheet A (Relative.cost σ A)).Siblings A)
local notation "originalBook" => fees σ A
include o s f z a u l t miss rt sib

theorem criterion (extra : Absorbed (originalBook).toSheet A q (q+d) H)
    (ds : Desc ((originalBook).owed q m H)) :
    RankedHigh originalBook A (priceStop A) q d ↔
      (originalBook).owed q m H = (originalBook).owed (q+d) m H := by
  refine ⟨fun w => (w.uncompressed.strict l t miss).1,fun same => ?_⟩
  have eq : ∀ i, A publicRow 2 i → quoteBody A (σ.fill A) i = Relative.cost σ A i :=
    fun i w => by rw [Relative.cost,if_pos w]
  have v := (step_read (empty_ok A (priceSheet A (Relative.cost σ A)))
    (compute _ _ _ q H)).valid l t sib
  have r := Relative.equal_owed s o eq z l t
  obtain ⟨b,D,e⟩ := Advance.due_ne _ ((priceBook A (Relative.cost σ A)).pos _) v m
  have b0 : (originalBook).owed q m H = mark m b :: D := r.trans e
  have k := desc_from_head ds (show Starts m ((originalBook).owed q m H) from ⟨_,_,b0⟩) (Table.lt l.paid.1)
  rw [b0] at k
  exact ranked o s (quote_at_source s o rt σ) sib eq f z a u l t miss
    ((paid o f a l t miss extra b0 k).mpr same) ds

theorem crossed (extra : Absorbed (originalBook).toSheet A q (q+d) H)
    (high : H < h) (hit : A h q (q+1)) : RankedHigh originalBook A (priceStop A) q d := by
  have left : (originalBook).owed q m H = [mark m (pureFee H.deg)] :=
    high_due l t (empty_ok A (priceSheet A (quoteBody A (σ.fill A)))) high hit
  have right : (originalBook).owed (q+d) m H = [mark m (pureFee H.deg)] :=
    high_due (returned o f l miss) t (empty_ok A (priceSheet A (quoteBody A (σ.fill A))))
      (high.trans_le (Failure.raised _ _ _)) (f.front hit)
  exact (criterion o s f z a u l t miss σ rt sib extra (by rw [left];simp [OY.Desc])).mpr (left.trans right.symm)

omit a u miss in
theorem first_public (top : SlotMax A (q+d) q publicRow) (p : PeakLate A q (q+d) v publicRow)
    (high : H < h) (hit : A h q (q+1)) : RankedHigh originalBook A (priceStop A) q d := by
  have miss : ¬ A H q (q+d) := by
    intro y
    have eq := le_antisymm (top.high y) (s.at_public o y (s.positive o y t).1).1
    rw [eq] at t;exact (Nat.lt_irrefl 0 t)
  exact crossed o s f z top.bit public_lt l t miss σ rt sib (public_absorbed o s (Table.lt z) p _ _) high hit
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
