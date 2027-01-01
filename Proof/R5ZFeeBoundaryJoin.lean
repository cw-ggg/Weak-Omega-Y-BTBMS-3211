import R5ZFeeBoundaryGate
/-! 辅助价表在早侧采用目标原价，真正能用的旧价稍后改回。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u x i j q d n y L : ℕ} {h g H : Addr}

def spliceCost (A B : Table) (q d i : ℕ) :=
  if i ≤ q then cost (right q d) B i else cost (left q d) A i

local notation "K" => spliceCost A B q d
local notation "J" => cost (right q d) B
variable (w : Window A B q d g) (o : A.Ordered) (s : Anchors A) (c : Returns A)
    (r : Anchors B) (k : Returns B) (p : 2 ≤ q) (e : publicRow ≤ g) (pub : publicAt A q)
include w o s c r k e

theorem source : PriceSource A K := by
  intro f m h y t
  rw [spliceCost]
  split
  next l =>
    have lt := l.trans_lt w.last.earlier
    have b := quote_at_source r w.ord k (right q d) (issuer_before w.same lt y) ((early_test w o e l m h).1.mpr t)
    have same : pathOf A m = pathOf B m := by
      apply List.Pairwise.eq_of_mem_iff (path_sorted _ _) (path_sorted _ _)
      intro i
      rw [path_mem,path_mem]
      refine and_congr_right fun t => ?_
      have l0 := y.direct.1.left.trans lt
      rw [enabled,enabled,w.same (t.trans l0),w.same l0]
    rw [positionOf,same];exact b
  exact quote_at_source s o c _ y t

include p pub
variable (a : A.n = q+d+1) (b : B.n = q+d+d+1) (l : Local A q) (z : Closed B)
    {pk : A.Peak (q+d) H q} (v : Virtual pk B)
include a b l z v

theorem quotes : QuoteTrial A B q d g K J (priceStop A) (priceStop B) := by
  have t := natural_cuts w a b s o p e pub
  refine ⟨source w o s c r k e,quote_at_source r w.ord k _,twins r w.ord k z _,t.after,t.ends,?_,?_,?_⟩
  · intro i m h _ u _
    rw [spliceCost,if_pos (u.elim Eq.le (fun h => h.left.le))]
  · intro i m h y u h0
    rw [absoluteQuote,absoluteQuote,spliceCost,if_neg u.not_ge]
    exact later_cost w a b o s c r k p e pub y u h0
  intro i P t G
  exact gate w a b o s c r k p e pub v l

theorem heads : HeadTrial A B q d (priceBook A K) (priceBook B J) (priceStop A) (priceStop B) := by
  have x := quotes w o s c r k p e pub a b l z v
  have y := x.pieces w a b s o p e
  have u := empty_ok A (priceSheet A K)
  have u' := empty_ok B (priceSheet B J)
  have fees := y.publish w (still_of_virtual v) a b u u' (by omega)
  have pay := served w p (fun _ => e) a b s y.siblings u' fees
  have m := ranked w s o p e pay y.siblings u' x.right.tables x.right.legal
  exact ⟨m,m.directions w a,m.roots w a s o e,m.heads_list a⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary
