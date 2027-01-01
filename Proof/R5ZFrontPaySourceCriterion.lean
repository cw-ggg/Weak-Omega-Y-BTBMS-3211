import R5ZFrontPaySourceRoute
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

/-- Same conclusion as Fee.Route.reply, without Retained. -/
theorem reply (y : Route B A q x) (o : A.Ordered) (t : LastReturn A q x)
    (k : LastPaid A x m H) (w : m < q) (u : M.Siblings A) (cap : Fee.Admissible A M C) :
    tailAt B A q x ≤ Physical.scan (face B A q x) [] (total B A q) := by
  obtain ⟨v,b,i,act,p,n,c,l⟩ := y
  obtain ⟨e,j,h,start⟩ := separate u cap p k w
  obtain rfl := n.unique h
  have low : i < q := by
    obtain ⟨d,D,f⟩ := start
    have t : tag i d ∈ tailAt B A q x := by rw [f];exact List.mem_cons_self
    exact of_decide_eq_true (List.mem_filter.mp t).2
  rw [← e] at l
  have thru := inside_restore o t c p.late (Table.lt p.paid.1)
    (fun ⦃_ _⦄ a h => Table.branch p.paid.1 a h) low l
  exact bounded_reply (fun ⦃_ _⦄ f => query_left u cap f) thru start

/-- No ordering of the coins in either debt is assumed. -/
theorem route_iff (o : A.Ordered) (u : M.Siblings A) (cap : Fee.Admissible A M C)
    (t : LastReturn A q x) (p : PeakLate A q x q b) (l : LastPaid A q m H)
    (r : LastPaid A x m H) (k : 0 < H.deg) (v : Absorbed M A q x H) :
    Route B A q x ↔ (B).owed x m H ≤ (B).owed q m H := by
  refine ⟨?_,direct_route u cap t.eq.symm p l r k v⟩
  intro y
  have old := Table.lt l.paid.1
  have left : Physical.Starts m ((B).owed q m H) := Advance.due_ne _ ((B).pos _)
    ((step_read cap (compute _ _ _ _ _)).valid l k u) m
  obtain ⟨c,D,f⟩ := left
  have early := owed_before u cap r k
  obtain ⟨_,P,h,e⟩ := balance (R:=B) (a:=c) (D:=D) t.eq.symm (.inr ⟨_,p.paid.1⟩) v l r
    (by rw [Receipts.final,if_neg k.ne',f];rfl) (by
      rw [Receipts.final,if_neg k.ne'];exact fun i y => (early i y).trans_le old)
  have w := reply y o t r old u cap
  rwa [h,e,(credit_strict _).le_iff_le,Receipts.final,Receipts.final,if_neg k.ne',if_neg k.ne'] at w

end R5ZFrontPaySource
