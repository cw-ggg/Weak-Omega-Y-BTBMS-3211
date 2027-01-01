import R5ZChainArmsStack

/-! 任意后续闭合计数都不能只使用有限多个值。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY.Zero (arm arm_size tip)
open WeakE.Cover (Letter)
variable {A : Table} {h : Addr} {i t m n k : ℕ} {F : Table → Count → Prop} {p : Count}

theorem Counting.height (c : Counting F) (f : F A p) (o : Layer A) (v : A.n = i+1+1) (d : 4 ≤ i)
    (z : Levels A i (5+m)) (S : Finset (List Letter)) (b : Used F ⊆ (S : Set (List Letter))) :
    m ≤ (below S (p (branchAt 4 (5+m)) i (i+1)).val).card := by
  induction A using Table.wellFounded.transGen.induction generalizing p m with
  | h A ih =>
    obtain ⟨g,a,q⟩ := (split_last A (i+1)).resolve_left (fun y => y z.top.bit)
    have l := o.cross.active q d z.top.bit
    obtain ⟨s,u,left,right⟩ := c.drop f v q l
    have x {r} (y : Levels q.down i (5+r)) := ih _ (q.desc v) u (o.drop q l) q.down_n y
    rcases (Nat.le_of_lt_succ q.left).eq_or_lt with rfl|a'
    · obtain rfl := (z.top.maxAt q.bit).antisymm (q.high z.top.bit).1
      cases m with
      | zero => exact Nat.zero_le _
      | succ m =>
        have w := z.lower (t:=5+m) q (by omega) d o
        have e := right w.top 4 _ _ rfl rfl
        exact Nat.succ_le_of_lt ((x w).trans_lt (below_lt e (b ⟨A,p,_,_,f,z,rfl⟩)))
    have w := z.before q a'
    exact (x w).trans (Finset.card_le_card (below_mono _ (left a' z.top w.top 4 _ rfl)))

theorem levels (m : ℕ) : Levels (board (point 0 (m+1))) (5+m) (5+m) := by
  have q := third_peak 0 (m+1)
  change (board (point 0 (m+1))).Peak (5+m+1) (R5ZChain.hi 0) 4 at q
  refine ⟨ladder m,last_record (ladder m (5+m) (by omega) le_rfl) ?_⟩
  intro g u
  exact under_tip (valid u) (loc u).size ((q.high u).1.lt_of_ne (fun e => by have := (q.high u).2 e;omega)) (by omega)

theorem Counting.infinite (c : Counting F) (f : F (board (arm 0)) p) : (Used F).Infinite := by
  intro u
  let S := u.toFinset
  have b : Used F ⊆ (S : Set (List Letter)) := fun _ t => u.mem_toFinset.mpr t
  let m := S.card+1
  obtain ⟨s,g,_⟩ := c.step f (by rw [arm_size]) (tip 0) (by decide) m
  have y : board (point 0 (m+1)) = term (tip 0) (m+1) := by
    rw [point,R5Series.native _ (by rw [arm_size]) (tip 0)]
  rw [← y] at g
  have v := c.height g (layer_point _ _) (by rw [width];unfold locX;omega) (by omega) (levels m) S b
  exact (Nat.not_succ_le_self S.card) (v.trans (Finset.card_le_card (Finset.filter_subset _ _)))
end R5ZChainArms
