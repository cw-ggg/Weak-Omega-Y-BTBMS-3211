import R5ZFeeOuterReturn
/-! §11.3. 若入口早格的最高行不超过 B，源在首锚仍取到 B，预报整段旧格不变。 -/
set_option autoImplicit false
namespace R5Z.Outer
open OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {A B : Table} {H : Addr} {p d z x : ℕ}

def Ceiling (A : Table) (z : ℕ) (H : Addr) := ∀ ⦃i g⦄, A g i z → g ≤ H

theorem freeze (c : Ceiling A z H) (h : A H z x) : A.Return z x := by
  have y : ∀ ⦃i g⦄, A g i z → A g i x := fun ⦃_ _⦄ r => (Table.branch h (Table.lt r) (c r)).mpr r
  apply Dom.antisymm _ (Table.order h)
  exact fun ⦃_ _⦄ _ r k => (k (y r)).elim

theorem gap (m : A.Slide B p d (x+1)) (s : B.Same A (x+d)) (l : p < x)
    (c : Ceiling A (p+d) H) (h : A H p x) :
    Agree (col B (x+d)) (col A (p+d)) (p+d) := by
  have q := m.carry (Nat.lt_succ_self x) h
  rw [push_at,push_right l.le] at q
  have e : p+d < x+d := by omega
  have a : Ceiling B (p+d) (H.map (push p d)) := fun ⦃_ _⦄ r =>
    (c ((s e).mp r)).trans (Failure.raised _ p d)
  exact (freeze a q).symm.trans (s.match_col e _)

/-- 若源和目标在相应父上都达到阈值，首差只可能出现在着落点或以后。 -/
theorem mismatch (w : A.Over p d x) (c : Ceiling A (p+d) H) (h : A H p x)
    (t : A H (p+d) (x+d)) : ∃ B i g, A.Slide B p d (x+1) ∧ B.Same A (x+d) ∧
      p+d ≤ i ∧ i < x+d ∧ A g i (x+d) ∧ ¬ B g i (x+d) ∧
      ∀ j, i < j → j < x+d → ∀ u, B u j (x+d) ↔ A u j (x+d) := by
  obtain ⟨B,m,s,b⟩ := w.failed
  obtain ⟨i,g,l,u,n,v⟩ := b.witness
  refine ⟨B,i,g,m,s,le_of_not_gt ?_,l,u,n,v⟩
  intro e
  exact n ((((gap m s w.start c h).trans (freeze c t)) e).mpr u)

end R5Z.Outer
