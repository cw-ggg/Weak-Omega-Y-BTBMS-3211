import R5ZChainBillReturn

/-! 在臂根前截开时，后体贡献恰等于以后体首列为截点的原生权。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY.Segment R5ZChainContinue
open Ordinal
variable {T V : Table} {r a x p t j d n : ℕ} {g : Addr}

theorem internal (f : Grove r T) (l : 0 < r) (b : T.Peak a (bare r 1) r)
    (w : T.n = x+1) (q : T.Peak x g t) (h : r+1 ≤ t) : a ≤ t := by
  cases f with
  | nil e => have := b.left;have := b.bound;omega
  | mark y u =>
    obtain rfl := Nat.succ.inj (y.symm.trans w)
    obtain ⟨_,rfl⟩ := q.unique u;omega
  | @full _ p o _ =>
    have k := anchor_before o l b
    have m := o.length
    rcases m.eq_or_lt with e|e
    · obtain rfl : x = p+1 := by omega
      obtain ⟨_,rfl⟩ := q.unique o.tip;exact k
    rcases o.split e with ⟨_,y,u,_⟩|⟨_,_,_,y,u,d⟩
    · obtain rfl := Nat.succ.inj (y.symm.trans w)
      obtain ⟨_,rfl⟩ := q.unique u;exact k
    obtain rfl := Nat.succ.inj (y.symm.trans w)
    obtain ⟨_,rfl⟩ := q.unique u;omega

theorem factor (f : Grove r T) (l : 0 < r) (u : r < a)
    (b : a < T.n → T.Peak a (bare r 1) r) :
    wt (r+1) T = wt (r+1) (T.take a) + wt a T := by
  induction T using Table.wellFounded.induction with
  | h T ih =>
    rcases le_or_gt T.n a with e|e
    · rw [take_long e,wt_empty e,add_zero]
    rcases f.split (Nat.succ_le_of_lt u |>.trans_lt e) with ⟨x,w,q,o⟩|⟨x,g,t,q,w,h,k⟩
    · have m : a ≤ x := by omega
      have y := ih _ (goes_take w) o (fun z => (b e).transport ((take_same _ _).symm (lt_min_iff.mp z).1))
      rw [blocked w q (Nat.lt_succ_self _) q.left,blocked w q u m,y,take_take _ m,
        Order.succ_eq_add_one,Order.succ_eq_add_one,add_assoc]
    have m := internal f l (b e) w q h
    have y (n : ℕ) : wt (r+1) (term q n) = wt (r+1) (T.take a) + wt a (term q n) := by
      have z := ih _ (term_step q w m n).goes (k n)
        (fun _ => (b e).transport (term_pre q n (m.trans_lt q.left)).symm)
      rwa [term_cut _ _ (m.trans q.left.le)] at z
    rw [wt_limit q w h,wt_limit q w m,(isNormal_add_right _).map_iSup bddAbove_of_small]
    simp_rw [y]
end R5ZChainBill
