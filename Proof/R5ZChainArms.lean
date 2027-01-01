import R5ZChainArmsRange

/-! 零支总入口。仅余同根内行的计数不等式。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale (Table)
open R5Series (board wt)
open R5ZChain.HZY (C)
open R5ZChain.HZY.Cap (active)
open R5PointAnchor (child)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open Ordinal
variable {F : Table → Count → Prop} {n m k : ℕ} {p : Count}

theorem Counting.pair (y : Counting F) (u : F (board (point n m)) p) :
    wt 4 (board (point n m)) < R (child C 4) := by
  obtain ⟨_,_,a,b,c,d,_⟩ := launch n m
  exact (y.book.price ⟨layer_point n m,p,u,rfl⟩ (d p) a.chain.2.1 a.same c).trans_lt b

theorem Counting.next (y : Counting F) (u : F (board (third n m (k+1))) p) :
    wt 4 (board (third n m (k+1))) < R (child C 4) := by
  obtain ⟨_,_,_,b,_,_,v⟩ := launch n m
  obtain ⟨_,_,_,e,c,d,f,h⟩ := v k p
  have l : Layer (board (third n m (k+1))) := by
    rw [native_third];exact (layer_point n m).copy (third_peak n m) le_rfl _
  exact (y.book.price ⟨l,p,u,rfl⟩ h f.shape e c).trans_lt (d.trans b)

theorem Counting.result (y : Counting F) (m k : ℕ → ℕ)
    (v : ∀ n, ∃ p, F (board (third (n+1) (m n) (k n+1))) p) :
    rho (R5ZChain.branch 0 0) ≤ R (child C 4) ∧ rho (R5ZChain.branch 0 0) < R (child C 5) ∧ rho (R5ZChain.branch 0 0) < R C := by
  have e : rho (R5ZChain.branch 0 0) ≤ R (child C 4) := by
    rw [← cofinal m k];apply Ordinal.iSup_le;intro n
    obtain ⟨_,u⟩ := v n;exact (y.next u).le
  exact ⟨e,e.trans_lt (R5PointAnchor.increasing active (by decide)),
    e.trans_lt (R5PointAnchor.smaller active.ne _)⟩

theorem criterion (v : ∀ n, ∃ (F : Table → Count → Prop) (p : Count),
    Counting F ∧ F (board (third (n+1) 0 1)) p) :
    rho (R5ZChain.branch 0 0) ≤ R (child C 4) ∧ rho (R5ZChain.branch 0 0) < R (child C 5) ∧ rho (R5ZChain.branch 0 0) < R C := by
  have e : rho (R5ZChain.branch 0 0) ≤ R (child C 4) := by
    rw [← cofinal (fun _ => 0) (fun _ => 0)];apply Ordinal.iSup_le;intro n
    obtain ⟨_,_,y,u⟩ := v n;exact (y.next u).le
  exact ⟨e,e.trans_lt (R5PointAnchor.increasing active (by decide)),
    e.trans_lt (R5PointAnchor.smaller active.ne _)⟩
end R5ZChainArms
