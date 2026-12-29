import R5HighLowZero
import R5HighStart

/-! 无提取弱岩浆对普通高位种子的逐项严格下界。 -/
set_option autoImplicit false
namespace R5HighLow
open OmegaY.PTO R5WEqualityWindow
open R5TriProbe (R node)

theorem lower (D n : ℕ) :
    rho (child (root (D+2)) n) < R (R5TriProbe.child (D+1) n) := by
  obtain ⟨X,p,h,w,l⟩ := R5HighStart.start D n
  exact rank_of_cover (initial_cover (D:=D) h w l) p

theorem all_children (k n : ℕ) :
    rho (child (root (k+1)) n) < R (R5TriProbe.child k n) := by
  cases k with
  | zero => exact Bare.zero n
  | succ d => exact lower d n

theorem pointwise {k : ℕ} (_hk : 1 ≤ k) (n : ℕ) :
    rho (child (root (k+1)) n) < R (R5TriProbe.child k n) := all_children k n

theorem all_seeds (k : ℕ) : b (k+1) ≤ R (node k) := by
  apply (first_cofinal (root (k+1)) (OmegaY.Expansion.Dynamics.seed_nonempty _)).2
  rintro _ ⟨n,rfl⟩
  exact Order.succ_le_iff.mpr ((all_children k n).trans
    ((R5TriProbe.compare _ _).mpr (R5TriProbe.children k n).2))

theorem seed_le {k : ℕ} (_hk : 1 ≤ k) : b (k+1) ≤ R (node k) := all_seeds k

theorem seed_lt_term {k : ℕ} (hk : 1 ≤ k) : b (k+1) < termRank k :=
  (seed_le hk).trans_lt (R5TriProbe.upper_rank k)

end R5HighLow
