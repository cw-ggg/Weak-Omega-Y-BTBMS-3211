import R5HighUpNamed
import R5HighLow
import R5HighFuseHead

/-! 只余高位反向。合并已知正向比较与旧部执行的障碍。 -/
set_option autoImplicit false
namespace R5HighUp
open OmegaY.PTO OmegaY.PTO.Gap Thin Reduct R5WEqualityWindow
open HeadClock.OldDef (Base Obj)
open R5HighAux.Old (Tables Oracle Stored Solves)
variable {K n : ℕ}

theorem Ready.fuse {B : Base} (b : Ready B) : R5HighFuse.Base B.H :=
  ⟨b.names,b.hc,b.vl,b.no⟩

/-- 逐项严格反向界即足以得到实际同构。 -/
theorem seed (K : ℕ)
    (hi : ∀ n, R5TriProbe.R (R5TriProbe.child (K+1) n) < rho (child (root (K+2)) (2*n+60))) :
    R5TriProbe.follow (BTBMS.seed 3) (R5TriProbe.address (K+1)) = some (R5TriProbe.L (K+1)) ∧
    R5TriProbe.R (R5TriProbe.node (K+1)) = b (K+2) ∧
    termRank K < b (K+2) ∧ b (K+2) < termRank (K+1) ∧
    Nonempty (pred (R5TriProbe.node (K+1)).val ≃r Subrel Before (fun y => Before y (root (K+2)))) :=
  endpoint K (R5HighLow.lower K) hi

/-- 等秩失败将锁定一个下标，此后才任取表程序。 -/
theorem seed_failure (K : ℕ) (fail : R5TriProbe.R (R5TriProbe.node (K+1)) ≠ b (K+2)) :
    ∃ n, ∀ P : Tables K (n+6), ∃ B : Base, R5HighFuse.Base B.H ∧ Ready B ∧
      Checks B (K+1) n ∧ (∃ z, oldGraph B (K+1) n z) ∧
      ∃ T : Obj B → Oracle K (n+6) B, Stored B T ∧ ∀ z, Solves P z (T z) := by
  have neg : ¬∀ n, R5TriProbe.R (R5TriProbe.child (K+1) n) <
      rho (child (root (K+2)) (2*n+60)) := fun h => fail (seed K h).2.1
  obtain ⟨n,h⟩ := not_forall.mp neg
  refine ⟨n,fun P => ?_⟩
  obtain ⟨B,r,t,z,w⟩ := namedExecution P h
  exact ⟨B,r.fuse,r,t,z,w⟩

end R5HighUp
