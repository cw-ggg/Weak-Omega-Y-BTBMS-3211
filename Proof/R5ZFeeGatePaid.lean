import R5ZFeeGatePrice
/-! 星号片当前组的未满原单及账面差，从真实末位、副列区间和内部内容得到。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Failure.FeeStar
open OY Fee Fee.Pieces OmegaY.Normalization.Scale Table Outer
noncomputable section
variable {A B : Table} {q d i j f t : ℕ} {g h H P R : Addr} {γ β ν : Type}
    [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β] [LinearOrder ν] [OrderBot ν]
    {D E : Fill γ β ν}
local notation "src" => quoteAll A (priceStop A) D
local notation "dst" => quoteAll B (priceStop B) E

variable (w : Window A B q d g) {p : A.Peak (q+d) R q} (v : Virtual p B)
    (a : A.n = q+d+1) (b : B.n = q+d+d+1) (s : Anchors A) (o : A.Ordered) (k : Local A q)
    (pub : publicAt A q) (fee : publicRow ≤ g)
    (left : SortedBodies A (priceStop A) D) (right : SortedBodies B (priceStop B) E)
    (shared : SharedFills A q d D E) (inside : Fills A B q d D E)
include w v a b s o k pub fee left right shared inside

theorem Window.last_material : LastPiece B q d g (pricePlus B) (fromPrice B dst) := by
  intro i P t H eq sc l u n z
  subst g
  have y := w.extra_copy v a b s o k pub fee sc l u n z
  have q2 := pub.elim (fun e => e.ge) (fun e => (Table.lt e).le)
  have l0 := y.raised.direct.1.left
  have f := left.source o
  refine ⟨fun b => ((price_plus y.old).mp b).1 y.prior,?_,?_⟩
  · exact fun ⦃_ _⦄ k b => (y.base k b).trans_eq (main_some.mp u).1.2.2
  rw [f.copied (right.source w.ord) w a b (by omega) l0 y.raised
    (fun t => inside.quote w a b s o q2 fee pub y.raised l0 t),f.fixed y.raised y.strict,extra_material w o k y shared left right]

theorem Window.last_price (eq : g = Addr.tip P q t) (sc : Scope B q i (q+d)) (l : i < q+d)
    (u : main B i (P.tip q 0) = some H) (n : ¬ Continued B i H) (z : ¬ pricePlus B (i+d)) :
    ¬ pricePlus B i ∧ (∀ ⦃h j⦄, q ≤ j → B h j (q+d) → h ≤ P.tip q 0) ∧
      bill (fromPrice B dst (i+d)) = plusUnit (bill (fromPrice B dst i)) := by
  obtain ⟨r,c,y⟩ := w.last_material v a b s o k pub fee left right shared inside eq sc l u n z
  exact ⟨r,c,by rw [y];exact bill_extra _⟩
end
end R5Z.Failure.FeeStar
