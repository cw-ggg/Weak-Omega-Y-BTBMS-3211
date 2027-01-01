import R5ZChainArmsPrefix

/-! 对整棵零支局部树证明两层地址限制。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY.Zero (root)
variable {A B : Table} {h g u : Addr} {a x n i j t k : ℕ}

abbrev Layer := Ceiling 1

theorem Layer.step (o : Layer A) (e : Edge 4 B A) : Layer B := by
  cases e with
  | take => exact ⟨o.cross.take _,fun ⦃_ _ _⦄ l b => o.all l (take_bit.mp b.bit).2⟩
  | copy _ q l t b => rw [term_eq q t b];exact o.copy q l _

theorem Layer.path (o : Layer A) (e : Relation.ReflTransGen (Edge 4) B A) : Layer B := by
  induction e with
  | refl => exact o
  | tail _ e ih => exact ih (o.step e)

theorem layer_root : Layer (board (R5ZChain.branch 0 0)) := by
  have w := root.1
  have eq : board (R5ZChain.branch 0 0) = (R5ZChain.T 0).take 8 := by
    rw [R5Series.board,R5ZChain.board,R5ZChain.tilesAt,term_zero]
  constructor
  · rw [eq];intro h i j y z p
    exact ⟨(R5ZChain.narrow_root z y (take_bit.mp p).2).1,by decide⟩
  intro h i j m b
  have z := Table.bound b.bit;rw [w] at z
  have f := Table.lt b.bit
  have l : h ≤ R5ZChain.hi 0 := by
    have v := b.bit;rw [eq] at v
    have y := (take_bit.mp v).2
    rcases (show j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl|rfl|rfl
    · exact (R5ZChain.fifth _).bound y
    · change col (R5ZChain.T 0) 6 _ _ at y;rw [R5ZChain.sixth] at y
      exact y.elim And.right fun v => v.2.2
    exact (R5ZChain.HZY.Zero.peak.high y).1
  rcases m.eq_or_lt with rfl|m
  · exact l
  exact l.trans (Addr.tip_left .sky m 1 1).le
end R5ZChainArms
