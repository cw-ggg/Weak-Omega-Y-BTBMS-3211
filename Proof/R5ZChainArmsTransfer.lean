import R5ZChainArmsCofinal

/-! 将弱侧价字条件送到实际严格初段秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open R5ZChain R5ZChain.HZY
open R5ZChain.HZY.Zero (Aligned)
open OmegaY.Normalization.Scale (Table)
open R5Series (board wt)
open OmegaY.PTO (rho)
open WeakE.Cover (Shape)
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open Ordinal
variable {T : Table} {r : Graph} {X : WeakE.Segment} {z : Cut} {n m k : ℕ}

theorem price (p : Schedule T r) (h : Models X r) (sh : Shape X) (f : X.val = code z)
    (l : Aligned T (code z)) : wt 4 T ≤ R z := by
  have v := enter p sh h;rw [f] at v
  exact v.elim (fun a => (a.close l.1).le) (arms.price l)

theorem supply (n m : ℕ) : ∃ X z, Actual X z (size n m) ∧ R z < R (child C 5) ∧
    Aligned (board (point n m)) (code z) ∧ Models X (strip (size n m)) ∧
    ∀ k, ∃ Y : WeakE.Segment, ∃ t : Cut, Y.val = code t ∧
      Aligned (board (third n m (k+1))) (code t) ∧ R t < R z ∧
      Response X Y (size n m) 2 (k+1) middle ∧ Models Y (after (size n m) (k+1)) := by
  obtain ⟨X,z,d,l⟩ := entry n m
  refine ⟨X,z,d,l,?_,initial_graph d.chain,marker d⟩
  rw [Aligned,Zero.Frame,← d.same,width,d.chain.1]
  unfold locX;exact ⟨⟨by omega,by omega,d.pre⟩,by omega⟩

theorem from_strip (p : Schedule (board (point n m)) (strip (size n m))) :
    wt 4 (board (point n m)) < R (child C 5) := by
  obtain ⟨_,_,d,l,b,h,_⟩ := supply n m
  exact (price p h d.chain.2.1 d.same b).trans_lt l

theorem from_marker (p : Schedule (board (third n m (k+1))) (after (size n m) (k+1))) :
    wt 4 (board (third n m (k+1))) < R (child C 5) := by
  obtain ⟨_,_,_,l,_,_,s⟩ := supply n m
  obtain ⟨_,_,e,a,b,t,h⟩ := s k
  exact (price p h t.shape e a).trans_lt (b.trans l)

theorem bound (m k : ℕ → ℕ)
    (p : ∀ n, Schedule (board (third (n+1) (m n) (k n+1))) (after (size (n+1) (m n)) (k n+1))) :
    rho (R5ZChain.branch 0 0) ≤ R (child C 5) ∧ rho (R5ZChain.branch 0 0) < R C := by
  suffices u : rho (R5ZChain.branch 0 0) ≤ R (child C 5) from ⟨u,u.trans_lt (R5PointAnchor.smaller Cap.active.ne _)⟩
  rw [← cofinal m k]
  exact Ordinal.iSup_le fun n => (from_marker (p n)).le

theorem simple (p : ∀ n, Schedule (board (third (n+1) 0 1)) (after (size (n+1) 0) 1)) :
    rho (R5ZChain.branch 0 0) < R C := (bound (fun _ => 0) (fun _ => 0) p).2

theorem strip_bound (m : ℕ → ℕ)
    (p : ∀ n, Schedule (board (point (n+1) (m n))) (strip (size (n+1) (m n)))) :
    rho (R5ZChain.branch 0 0) < R C := by
  refine lt_of_le_of_lt ?_ (R5PointAnchor.smaller Cap.active.ne 5)
  rw [← cofinal m (fun _ => 0)]
  exact Ordinal.iSup_le fun n => ((third_lt _ _ _).1.trans (from_strip (p n))).le
end R5ZChainArms
