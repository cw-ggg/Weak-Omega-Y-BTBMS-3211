import R5ZChainBillLift

/-! 只移动从某一臂根开始的后缀。先前已附加的整份都放在右加数以前。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY.Segment R5ZChainContinue
open OneY.Normalization (push)
open Ordinal
open scoped Ordinal
variable {T V : Table} {r a x p t j d n : ℕ} {g : Addr}

theorem suffix (f : Grove r T) (l : 2 < r) (u : r < a) (v : a ≤ T.n)
    (b : a < T.n → T.Peak a (bare r 1) r) :
    ∃ δ : Ordinal.{0}, wt (r+1) T = wt (r+1) (T.take a) + δ ∧
      ∀ ⦃V : Table⦄ ⦃d : ℕ⦄, T.Slide V a d T.n → V.n = T.n+d →
        (a+d < V.n → V.Peak (a+d) (bare r 1) r) → Grove r (V.take (a+d)) →
        Grove r V ∧ wt (r+1) V = wt (r+1) (V.take (a+d)) + δ := by
  induction f with
  | nil w =>
    refine ⟨0,by rw [take_long (by omega),add_zero],?_⟩
    intro V d _ e _ k
    rw [take_long (by omega : V.n ≤ a+d)] at k ⊢;exact ⟨k,(add_zero _).symm⟩
  | @mark T p w q _ ih =>
    rcases v.eq_or_lt with e|e
    · refine ⟨0,by rw [take_long e.ge,add_zero],?_⟩
      intro V d _ y _ k
      rw [take_long (by omega : V.n ≤ a+d)] at k ⊢;exact ⟨k,(add_zero _).symm⟩
    have m : a ≤ p := by omega
    obtain ⟨δ,x,y⟩ := ih (by rw [take_n];omega) (fun h => (b e).transport
      ((take_same T p).symm (lt_min_iff.mp h).1))
    rw [take_take _ m] at x
    refine ⟨δ+1,?_,?_⟩
    · rw [blocked w q (Nat.lt_succ_self _) q.left,x,Order.succ_eq_add_one,add_assoc]
    intro V d z g h k
    have t := (Grid.Roll.pre (A:=T) (B:=V) (a:=a) (d:=d) ⟨by omega,g,z⟩ m q.bound.le)
    have o := h (by omega)
    obtain ⟨f',r'⟩ := y t.move t.length
      (fun l => o.transport ((take_same V _).symm (lt_min_iff.mp l).1))
      (by rw [take_take _ (Nat.add_le_add_right m d)];exact k)
    have q' : V.Peak (p+d) (bare r 1) r := by
      rcases m.eq_or_lt with rfl|m
      · exact o
      have t' := (z.restrict q.bound).peak (.push m _) q
      rw [push_right m.le,push_left u,map_left (valid q.bit) (show (bare r 1).size ≤ a from u)] at t'
      exact t'
    refine ⟨.mark (by omega) q' f',?_⟩
    rw [take_take _ (Nat.add_le_add_right m d)] at r'
    rw [blocked (by omega) q' (Nat.lt_succ_self _) q'.left,r',Order.succ_eq_add_one,add_assoc]
  | @full T p o _ ih =>
    rcases v.eq_or_lt with e|e
    · refine ⟨0,by rw [take_long e.ge,add_zero],?_⟩
      intro V d _ y _ k
      rw [take_long (by omega : V.n ≤ a+d)] at k ⊢;exact ⟨k,(add_zero _).symm⟩
    have m := anchor_before o (by omega) (b e)
    obtain ⟨δ,x,y⟩ := ih (by rw [take_n];omega) (fun h => (b e).transport
      ((take_same T p).symm (lt_min_iff.mp h).1))
    rw [take_take _ m] at x
    refine ⟨δ+ω^(1+wt (p+2) T),by rw [o.formula,x,add_assoc],?_⟩
    intro V d z g h k
    have t := (Grid.Roll.pre (A:=T) (B:=V) (a:=a) (d:=d) ⟨by omega,g,z⟩ m o.root.bound.le)
    have w := h (by omega)
    obtain ⟨f',r'⟩ := y t.move t.length
      (fun l => w.transport ((take_same V _).symm (lt_min_iff.mp l).1))
      (by rw [take_take _ (Nat.add_le_add_right m d)];exact k)
    obtain ⟨o',q⟩ := arm_lift o u m z g w
    rw [take_take _ (Nat.add_le_add_right m d)] at r'
    exact ⟨.full o' f',by rw [o'.formula,r',q,add_assoc]⟩
end R5ZChainBill
