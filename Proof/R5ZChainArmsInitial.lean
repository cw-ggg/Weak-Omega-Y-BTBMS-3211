import R5ZChainArmsNested

/-! 任意内行计数都由初始统一顶价覆盖。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain (hi)
open R5ZChain.HZY.Zero (root arm arm_size tip)
variable {A : Table} {h : Addr} {i j a x k n m : ℕ}

def Under (A : Table) := ∀ ⦃h i j⦄, 4 ≤ i → RecordEdge A h i j → h ≤ hi 0

theorem under_root : Under (board (R5ZChain.branch 0 0)) := by
  intro h i j l b
  have z := Table.bound b.bit;rw [root.1] at z
  have f := Table.lt b.bit
  have v := b.bit
  rw [R5Series.board,R5ZChain.board,R5ZChain.tilesAt,term_zero] at v
  have y := (take_bit.mp v).2
  rcases (show j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl|rfl|rfl
  · exact (R5ZChain.fifth _).bound y
  · change col (R5ZChain.T 0) 6 _ _ at y;rw [R5ZChain.sixth] at y
    exact y.elim And.right fun v => v.2.2
  exact (R5ZChain.HZY.Zero.peak.high y).1

theorem Under.copy (o : Under A) (q : A.Peak x h a) (l : 4 < a) (n : ℕ) : Under (term q n) := by
  have aux {k : ℕ} {u : Addr} (z : u ≤ hi 0) : u.map (mv x a k) ≤ hi 0 := by
    have e := (shiftMono a (k*(x-a))).monotone z
    rwa [map_left (h:=hi 0) (by exact ⟨trivial,Nat.zero_le _,trivial⟩) (show (hi 0).size ≤ a from l)] at e
  intro g i j m b
  cases origins q b with
  | old _ _ v => exact aux (o (unmoved l.le m) v)
  | lower _ p v _ => exact aux (o (l.le.trans p.le) v)
  | root _ _ f => exact aux (f.le.trans (o l.le (peak_edge q)))

theorem under_point (n m : ℕ) : Under (board (point n m)) := by
  have z := under_root.copy root.2 (by decide) n
  rw [← R5Series.native _ root.1] at z
  rw [point,R5Series.native _ (by rw [arm_size];omega) (tip n)]
  exact z.copy (tip n) (by omega) m

theorem complete_start (n m : ℕ) (p : Count) : Limited (board (point n m)) (fees p) := by
  intro h i j l b
  have z := under_point n m l b
  obtain ⟨_,v,_,_,w⟩ := band ((layer_point n m).kinds (l.trans (Table.lt b.bit).le) b.bit) (p h i j)
  have f : rootOf h ≤ 4 := le_of_not_gt fun t => (Addr.tip_left .sky t 1 0).not_ge (v.trans z)
  exact w.trans (high_mono (by omega))
end R5ZChainArms
