import R5SeriesFigureOffset
import R5SeriesFigureMaps

/-! 两个活动段的祖先地址互相平移时，原始底值只相差根处的常数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Series.Figure.Affine
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (Expr)
variable {s t : Expr} {d e x a n i : ℕ} {h : Addr}

theorem aligned (c : Cross (code s) d e) (u : Cross (code t) e d)
    (v : Maps d e (code s) (code t) (code s).n) (t' : Maps e d (code t) (code s) (code t).n)
    (w : len s = x+1) (z : len t = mv d e x + 1)
    (l : 0 < d) (b : 0 < e) (g : code s G d x) :
    num s.val x + num t.val e = num t.val (mv d e x) + num s.val d := by
  generalize bound : num s.val x = n
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    have dx := lt g
    have ex : e < mv d e x := (at_mv d e).symm.trans_lt ((mv_inc le_rfl).mpr dx)
    have size : (code s).n + e = (code t).n + d := by
      rw [code_n,w,code_n,z,mv];split <;> omega
    obtain r|⟨j,a,p⟩ := split_last (code s) x
    · exact (r g).elim
    have da := c.active p le_rfl g
    obtain ⟨q,v',t''⟩ := align c u size ((code_n _).trans w) v t' p da
    by_cases y : j = G ∧ a = d
    · obtain ⟨rfl,ad⟩ := y;subst a
      have m : G.map (mv d e) = G := by change bare (mv d e 0) 0 = G;rw [mv,if_pos l]
      have r : (code t).Peak (mv d e x) G e := by rw [m,at_mv] at q;exact q
      have h := base w l p
      have h' := base z b r
      omega
    have active : p.down G d x := by
      rcases da.eq_or_lt with rfl|k
      · exact (p.right_iff le_rfl).mpr ⟨g,(minG p.bit).lt_of_ne (fun h => y ⟨h.symm,rfl⟩)⟩
      exact (p.left_iff k).mpr ((branch p.bit k (minG p.bit)).mp g)
    obtain ⟨s',w',hs,a1,r1⟩ := reduce w p
    obtain ⟨t0,z',ht,a2,r2⟩ := reduce z q
    have p' : Cross (code s') d e := by rw [hs];exact c.down p da
    have q' : Cross (code t0) e d := by rw [ht];exact u.down q (mv_ge da)
    rw [← hs,← ht] at v' t''
    have o := ih _ (show num s'.val x < n by omega) p' q' v' t'' w' z' (by rw [hs];exact active) rfl
    rw [a1 _ dx,a2 _ ex] at o
    omega

theorem translate (c : Cross (code s) d e) (u : Cross (code t) e d)
    (v : Maps d e (code s) (code t) (code s).n) (t' : Maps e d (code t) (code s) (code t).n)
    (l : 0 < d) (b : 0 < e) (g : code s G d x) :
    num s.val x + num t.val e = num t.val (mv d e x) + num s.val d := by
  have dx := lt g
  have ex : e < mv d e x := (at_mv d e).symm.trans_lt ((mv_inc le_rfl).mpr dx)
  let s' := OmegaY.Expansion.Dynamics.take s (x+1)
  let t0 := OmegaY.Expansion.Dynamics.take t (mv d e x+1)
  have w : len s' = x+1 := by
    have y := bound g;rw [code_n] at y
    change (s.val.take (x+1)).length = _
    rw [List.length_take,min_eq_left y]
  have z : len t0 = mv d e x+1 := by
    have y := bound (v le_rfl (bound g) g);rw [code_n] at y
    change (t.val.take (mv d e x+1)).length = _
    rw [List.length_take,min_eq_left y]
  have v' : Maps d e (code s') (code t0) (code s').n := by
    unfold s' t0;rw [code_take,code_take]
    intro h i j a _ f
    obtain ⟨k,r⟩ := take_bit.mp f
    have y := a.trans (lt r).le
    exact take_bit.mpr ⟨by unfold mv;split_ifs <;> omega,v a (bound r) r⟩
  have t'' : Maps e d (code t0) (code s') (code t0).n := by
    unfold s' t0;rw [code_take,code_take]
    intro h i j a _ f
    obtain ⟨k,r⟩ := take_bit.mp f
    have y := a.trans (lt r).le
    unfold mv at k
    exact take_bit.mpr ⟨by unfold mv;split_ifs at * <;> omega,t' a (bound r) r⟩
  have r := aligned (by unfold s';rw [code_take];exact c.take _)
    (by unfold t0;rw [code_take];exact u.take _) v' t'' w z l b
    (by unfold s';rw [code_take];exact take_bit.mpr ⟨by omega,g⟩)
  change num (s.val.take (x+1)) x + num (t.val.take (mv d e x+1)) e =
    num (t.val.take (mv d e x+1)) (mv d e x) + num (s.val.take (x+1)) d at r
  rw [num_take _ (by omega),num_take _ (by omega),num_take _ (by omega),num_take _ (by omega)] at r
  exact r

end R5Series.Figure.Affine
