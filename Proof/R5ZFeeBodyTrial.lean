import R5ZFeeReview
/-! 真实切口和逐份低片读取给出的高位试写。共同前缀与移号段的递归内容分开检查。 -/
set_option autoImplicit false
set_option maxHeartbeats 2650000
namespace R5Z.Failure.FeeStar
open OY Fee Fee.Pieces OmegaY.Normalization.Scale Table Outer
noncomputable section
variable {A B C : Table} {q d j : ℕ} {g R : Addr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {D E : Fill γ β ν}

def reading (A : Table) (D : Fill γ β ν) := priceBook A (quoteBody A D)

structure TrialBodies (A B : Table) (q d : ℕ) (D E : Fill γ β ν) : Prop where
  left : SortedBodies A (priceStop A) D
  right : SortedBodies B (priceStop B) E
  siblings : SiblingRead B E
  before : BeforeLocal B (q+d)
  common : SharedFills A q d D E
  across : 5 < q → CrossingFill A B q D E
  later : Fills A B q d D E

variable (h : TrialBodies A B q d D E) (w : Window A B q d g)
    {p : A.Peak (q+d) R q} (v : Virtual p B) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
    (s : Anchors A) (o : A.Ordered) (l : Local A q) (pub : publicAt A q) (e : publicRow ≤ g)
    (k : First C q d j) (c : C.Same A (q+d)) (r : C.Ordered) (z : C g q (q+d))
include h w v a b s o l pub e k c r z

theorem TrialBodies.quote : QuoteTrial A B q d g (quoteBody A D) (quoteBody B E) (priceStop A) (priceStop B) := by
  have q0 : 2 ≤ q := pub.elim (fun v => v.ge) (fun v => (Table.lt v).le)
  have cut := natural_cuts w a b s o q0 e pub
  have localB := l.copy w.slide (by omega)
  have x : CrossingFill A B q D E := (le_or_gt q 5).elim (small_clear s o pub) h.across
  refine ⟨h.left.source o,h.right.source w.ord,h.siblings.twins h.right w.ord localB h.before,
    cut.after,cut.ends,?_,?_,?_⟩
  · intro i m H y n t
    exact early_quote w o k c r z e h.common x y n t
  · intro i m H y n t
    exact h.later.quote w a b s o q0 e pub y n t
  intro i P t H
  exact w.last_price v a b s o l pub e h.left h.right h.common h.later

theorem TrialBodies.heads : HeadTrial A B q d (reading A D) (reading B E) (priceStop A) (priceStop B) := by
  have q0 : 2 ≤ q := pub.elim (fun v => v.ge) (fun v => (Table.lt v).le)
  have x := h.quote w v a b s o l pub e k c r z
  have y := x.pieces w a b s o q0 e
  have u := empty_ok A (priceSheet A (quoteBody A D))
  have u' := empty_ok B (priceSheet B (quoteBody B E))
  have fees := y.publish w (still_of_virtual v) a b u u' (by omega)
  have pay := served w q0 (fun _ => e) a b s y.siblings u' fees
  have m := ranked w s o q0 e pay y.siblings u' x.right.tables x.right.legal
  exact ⟨m,m.directions w a,m.roots w a s o e,m.heads_list a⟩
end
end R5Z.Failure.FeeStar
