import R5ZChainNestedMove

/-! 由真实表构造闭合计数，接入共尾判据得到零支的绝对秩严格上界。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainNested
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5ZChainArms
open R5Series hiding mv
open OneY.Normalization (push)
variable {A B : Table} {h g : Addr} {r t u i j a x n k : ℕ}

theorem trim_price (A : Table) (r j t x : ℕ) : scan (A.take x) r j (t+1) ≤ scan A r j (t+1) := by
  have y : push (t+1) 0 t = t := push_left (Nat.lt_succ_self _)
  nth_rw 1 [← y]
  refine compare_push (a:=t+1) 0 ?_ ?_ (fun h => ((Nat.lt_succ_self _).not_ge h).elim)
  · intro i l p
    rw [push_left (Nat.lt_succ_of_le l)] at p
    exact (take_bit.mp p).2
  intro i l _ p
  rw [push_left (Nat.lt_succ_of_le l)] at p
  obtain ⟨u,b,g,w⟩ := p
  exact ⟨u,(take_bit.mp b).2,g,(take_bit.mp w).2⟩

def State (A : Table) (p : Count) := Good A ∧ p = price A

theorem counting : Counting State := by
  constructor
  · rintro A _ x ⟨o,rfl⟩ _ _
    refine ⟨_,⟨o.trim _,rfl⟩,?_⟩
    intro g i j _ _ _ r t eq
    subst g
    exact digits_lt.monotone (trim_price A r j t x)
  rintro A _ x g a ⟨o,rfl⟩ size q d n
  exact ⟨_,⟨o.copy size q d _,rfl⟩,nested o size q d _⟩

theorem pair (n m : ℕ) : wt 4 (board (point n m)) < R5TriProbe.R (R5PointAnchor.child R5ZChain.HZY.C 4) :=
  counting.pair ⟨good_point n m,rfl⟩

open R5ZChain.HZY (C)
open OmegaY.PTO (rho)
open R5PointAnchor (child)
open R5TriProbe (R)

theorem bounds : rho (R5ZChain.branch 0 0) ≤ R (child C 4) ∧
    rho (R5ZChain.branch 0 0) < R (child C 5) ∧ rho (R5ZChain.branch 0 0) < R C := by
  apply criterion
  intro n
  refine ⟨State,_,counting,?_,rfl⟩
  rw [native_third]
  exact (good_point _ _).copy (width _ _) (third_peak _ _) le_rfl _

theorem result : rho (R5ZChain.branch 0 0) < R C := bounds.2.2
end R5ZChainNested
