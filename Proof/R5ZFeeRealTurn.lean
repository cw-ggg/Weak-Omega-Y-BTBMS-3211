import R5ZFeePost
/-! 真实 Q₀、Q 作为 Connect 两侧见证。只切各自私段后的第一实列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {r i x m q j d : ℕ} {A B : Table}
    {h g b c H : Addr} {R : Receipts α} {M : Sheet α} {C : Cash α} {X : List ℕ}
local notation "booked" => book A M C

theorem actual_next (o : A.Ordered) (p : LastPaid A r m H) (t : 0 < H.deg)
    (a : Quiet A q r ground (initial H r)) (s : Band A H r g) (l : LastPaid A (r+1) r g)
    (w : 0 < g.deg) (n : ¬ M.plus (r+1)) (ret : Retained booked A)
    (v : M.Siblings A) (cap : Admissible A M C) (z : ground ≤ b) (high : b < H.tip r 0)
    (y : link A r H = some x) (f : Trace (col A x) x (H ≤ ·) X) :
    let P := lowPrior M A r H (aboveGate b)
    let Q := offered booked A r H b
    ((booked).atRow r H).later = returnLow P Q.1 ((booked).paid A x (H ≤ ·) X) ∧
      (X ≠ [] → Q.1 = P) := by
  have receipt := (actual_post o p t a s l w n ret v cap z high).2
  obtain ⟨_,seg⟩ := sections_spec p t a
  have u := (seg.locate p t o a y).2
  have pos := (post_link o p t a).mp y
  have valid : (booked).ValidAt A x (b < ·) := fun ⦃_ _⦄ p _ t => (step_read cap (compute _ _ _ _ _)).valid p t v
  have offer : offered booked A r H b =
      (lowActual M A r x (aboveGate b), (booked).paid A x (H ≤ ·) X) := by
    rw [offered,← pos.1,if_pos pos.2.1,u.personal p t v valid z high,later_charge _ f];rfl
  dsimp only
  rw [offer] at receipt ⊢
  exact ⟨receipt,(low_follow (R:=booked) (keep:=aboveGate b) u p t s l w v (decide_eq_false z.not_gt)
    (decide_eq_true high) f).2⟩

theorem reopen_actual (f : First A q d j) (o : A.Ordered) (k : Retained booked A)
    (p : Couple booked A q d j r m H g) (n : ¬ M.plus (r+1))
    (l : Quiet A q r ground (initial H r)) (u : Quiet A (q+d) (r+d) ground (initial H (r+d)))
    (e : (sections A r H).map (moveWord q d) = sections A (r+d) H) (w : Forecast A B q d j)
    (v : M.Siblings A) (cap : Admissible A M C)
    (z : ground ≤ b) (high : b < H.tip r 0) (z' : ground ≤ c) (high' : c < H.tip (r+d) 0) :
    Connect booked A B q d r H := by
  cases y : link A r H with
  | none => left;rw [book_back p.endL p.level n,back,y];rfl
  | some x =>
    obtain ⟨s,a,b',t⟩ := same_link f o p.entry p.next p.pos l u e w y
    right
    refine ⟨x,ground,lowPrior M A r H (aboveGate b),(offered booked A r H b).1,
      lowPrior M A (r+d) H (aboveGate c),(offered booked A (r+d) H c).1,
      a,by rw [ground_fixed p.entry];exact b',?_,?_,?_⟩
    · intro i _ h _ _ _
      exact w.pre (Nat.add_lt_add_right (h.trans_le s) _)
    · intro _ h
      exact (actual_next o p.entry.left p.pos l p.left p.endL p.level n k v cap z high y h).1
    intro _ h
    exact actual_next o p.entry.right p.pos u p.right p.endR (by rw [Addr.deg_map];exact p.level)
      p.openR.1 k v cap z' high' t h
end
end R5Z.Fee

namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Failure
noncomputable section
variable {A : Table} {q r d j x i m : ℕ} {H h g b : Addr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {plus : ℕ → Prop} {z : ℕ → Material γ β ν} {C : Cash (Packet γ β ν)}
local notation "booked" => book A (sheet plus z) C

theorem Ordinary.post (k : Ordinary A q d j plus z C) (o : A.Ordered)
    (p : LastPaid A r m H) (t : 0 < H.deg) (s : Band A H r g) (l : LastPaid A (r+1) r g)
    (w : 0 < g.deg) (u : Unfilled booked r ((booked).name r)) (base : ground ≤ b) (high : b < H.tip r 0) :
    let P := lowPrior (sheet plus z) A r H (aboveGate b)
    let Q := offered booked A r H b
    Q.1 ≤ P ∧ ((booked).atRow r H).later = returnLow P Q.1 Q.2 :=
  actual_post o p t (k.prices.quiet p s w l u) s l w u.1 (k.sources o).kept
    (((k.sources o).inspected o).accounts o).siblings k.cap base high
end
end R5Z.Fee.Pieces
