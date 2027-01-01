import R5ZRaiseImageYPredict
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRaiseImageY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push pull)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZTreeY R5ZRaisedY R5ZRaiseGridY
open R5ZZoneYRun R5ZYZone
open R5Z.Outer.Y (State initial hidden advance delta)
variable {s t : Expr} {i j k n m : ℕ} {g h : Addr} {u v x y d pre : Word} {ds : Blocks}
variable {r L : ℕ}

theorem post (p : Twin t) (z : Projection s t) (v : Failure.Local (code s) 2) :
    Failure.Local (code t) 3 := by
  intro r L j l y
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have f := y.bound_end;have k := y.start;have w := z.1
  rw [code_n] at f
  have q := R5Z.Thin.over_return y
  have rs : (code s).Return r (r+L) := by
    rw [show r.succ+L=r+L+1 by omega,Nat.succ_eq_add_one,←push_right (by omega : 2 ≤ r),
      ←push_right (by omega : 2 ≤ r+L)] at q
    intro g i h
    unfold col;rw [z.2,z.2];exact q (pushMono 2 1 h)
  obtain ⟨u,a⟩ := R5Z.Thin.prediction (code_order _) y.width (by rw [code_n];omega) rs
  obtain ⟨b,c⟩ := R5Z.Thin.prediction (code_order _) y.width (by rw [code_n];omega) q
  have p' := twin_prediction p (by omega : 2 ≤ r) c
  obtain ⟨x,f'⟩ := p'.project
  obtain rfl := project_prediction p z (by omega) a c f'
  have h := c.fails.mp ⟨j,y⟩
  have lt₀ : u.val < s.val := by
    rcases lt_trichotomy u.val s.val with e|e|e
    · exact e
    · have d := a.width;rw [code_n,code_n,len,len,e] at d;have := y.width;omega
    exact (h.asymm (dup_lt (z.dup p) (f'.dup p') (a.pre.symm.restrict (by omega))
      (c.pre.symm.restrict (by omega)) w.symm f'.1.symm e)).elim
  obtain ⟨_,u⟩ := a.fails.mpr lt₀;exact v (by omega) u

theorem crossing7 (b : Input t) (l : 2 < j) (v : j < len t) (f : Floor t j)
    (z : R5ZTreeY.Closed (code t) j) (hit : (code t) second 2 j)
    (cap₀ : ∀ ⦃g⦄, (code t) g 2 j → g ≤ second) (good : Good t)
    (k : 2 ≤ r) (p : r < j) (a : j < i) (q : (code t).Return r i) : (code t).Return j i := by
  have high : (code t) second 1 i := by
    apply (q (by omega : 1 < r)).mp
    rcases k.eq_or_lt with rfl|k
    · exact (slot_four b.strong b.first).1
    by_contra n
    have low : (code t).Peak r G 2 := by
      refine ⟨linked b k (p.trans v),?_⟩
      intro g x w
      rcases lt_trichotomy x 2 with e|rfl|e
      · rcases R5ZTreeY.early b e w with rfl|rfl
        · exact ⟨le_rfl,fun _ => e.le⟩
        have : x = 1 := by
          by_contra h;exact gap.ne (b.strong.cross (by omega : x < 1) (by omega : 1 ≤ r) w).1.symm
        subst x;exact (n w).elim
      · rcases (minG w).eq_or_lt with rfl|h
        · exact ⟨le_rfl,fun _ => le_rfl⟩
        exact (n (Table.trans (slot_four b.strong b.first).1 w (above_min b.strong.toThin w h))).elim
      exact (z e ((lt w).trans p) a.le ((q (lt w)).mp w)).elim
    let s := Dynamics.take t (r+1)
    have d : len s = r+1 := List.length_take.trans (min_eq_left (p.trans v))
    have y : Same (code s) (code t) (r+1) := by unfold s;rw [code_take];exact take_same _ _
    have r₀ := low_digit d (low.transport (y.symm (Nat.lt_succ_self _)))
    rw [same_num y d.ge (p.trans v) (Nat.lt_succ_self _),same_num y d.ge (p.trans v) (by omega : 2 < r+1),b.four] at r₀
    have := f _ k p;omega
  have hi := good (l.trans a) ((bound high).trans_eq (code_n _)) high
  have top {g : Addr} (w : (code t) g 2 i) : g ≤ second := by
    by_contra n
    obtain ⟨_,_,e,y,u,_⟩ := code_order _ a l w (fun v => n (cap₀ v))
    exact z e y le_rfl u
  intro g x w
  rcases lt_trichotomy x 2 with e|rfl|e
  · have g₀ {r} (u : (code t) g x r) : g ≤ second := by
      rcases R5ZTreeY.early b e u with rfl|rfl;exact gap.le;exact le_rfl
    exact ⟨fun u => (branch hi e (g₀ u)).mpr ((branch hit e (g₀ u)).mp u),
      fun u => (branch hit e (g₀ u)).mpr ((branch hi e (g₀ u)).mp u)⟩
  · exact ⟨fun u => lower hi (loc u) (cap₀ u),fun u => lower hit (loc u) (top u)⟩
  exact iff_of_false (z e w le_rfl) (z e w a.le)

theorem attach7 (b : Input t) (l : 2 < j) (v : j < len t) (u : R5ZTreeY.Closed (code t) j)
    (hit : (code t) second 2 j) (cap₀ : ∀ ⦃g⦄, (code t) g 2 j → g ≤ second) (good : Good t)
    (f : Floor t j) (pre : Failure.Local ((code t).take j) 2) (post : Failure.Local (code t) j)
    (z : ∀ x, 2 < x → x < j → t.val.drop j ≤ t.val.drop x)
    (root : ∀ i, ¬(code t).Over 2 (j-2) i) : Failure.Local (code t) 2 := by
  have safe : ∀ r d i, 2 ≤ r → r+d ≤ j → j ≤ i+d → ¬ (code t).Over r d i := by
    intro r d i k g e y
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ j)
    have n := y.width
    rcases k.eq_or_lt with rfl|k
    · rcases (show 2 ≤ x by omega).eq_or_lt with rfl|p
      · exact root _ (by rw [show 2+d-2=d by omega];exact y)
      obtain ⟨X,s,h,q⟩ := y.failed
      have c := s.carry (by omega : x < i+1) (linked b p (by omega))
      rw [push_at,push_right p.le] at c
      rcases (show x ≤ i by omega).eq_or_lt with rfl|r
      · obtain ⟨_,_,w,q,g,_⟩ := q.1 (lt c) c (u (by omega) (lt c) le_rfl)
        exact u (by omega) q le_rfl g
      exact u (by omega) (lt c) le_rfl ((h (by omega : x+d < i+d)).mp c)
    exact (z _ (by omega : 2 < x) (by omega)).not_gt (smaller k y (by omega) (by omega) v u)
  intro r d i k y
  have y₀ := y.start
  rcases lt_or_ge (i+d) j with h|h
  · exact pre k (y.change ((take_same _ _).restrict h))
  rcases lt_or_ge r j with p|p
  case inr => exact post p y
  rcases le_or_gt (r+d) j with e|e
  · exact safe _ _ _ k e h y
  have g := crossing7 b l v f u hit cap₀ good k p e (R5Z.Thin.over_return y)
  apply split_return (A:=code t) (r:=r) (d:=j-r) (L:=r+d-j) (j:=i) _ (by omega) (by omega)
  · intro i u;have := u.start;exact safe _ _ _ k (by omega) (by omega) u
  · rwa [Nat.add_sub_of_le p.le]
  · rw [Nat.add_sub_of_le p.le];apply Failure.start (code_order _);rwa [Nat.add_sub_of_le e.le]
  rwa [show j-r+(r+d-j)=d by omega]
end R5ZRaiseImageY
