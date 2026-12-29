import R5SeriesPower

/-! 全对角表给出局部秩上界。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
noncomputable section
variable {A B : Table} {d e x a n i j b : ℕ} {h g : Addr}

namespace Maps
local notation "f" => mv d e

theorem global_bound (c : Cross A d e) (w : A.n + e = B.n + d)
    (v : Maps d e A B A.n) : wt d A ≤ B.rho := by
  induction B using Table.wellFounded.transGen.induction generalizing A with
  | h B ih =>
    apply wt_le
    intro C t
    cases t with
    | @take _ x z l =>
      have y : B.n = f x + 1 := by unfold mv; split <;> omega
      refine (ih _ (.single (goes_take y)) (c.take x) ?_ ?_).trans_lt
        (Table.step_lt (goes_take y))
      · rw [take_n,take_n]; omega
      intro h i j s _ t
      obtain ⟨r,b⟩ := take_bit.mp t
      exact take_bit.mpr ⟨(mv_inc (s.trans (lt b).le)).mpr r, v s (bound b) b⟩
    | @copy _ X x h a n z p l t wide =>
      have lx := l.trans p.left.le
      have y : B.n = f x + 1 := by unfold mv; split <;> omega
      rcases split_last B (f x) with blank|⟨g,b,q⟩
      · exact (blank (v l p.bound p.bit)).elim
      rw [term_eq p t wide]
      by_cases align : h.map f = g ∧ f a = b
      · obtain ⟨rfl,rfl⟩ := align
        have st := term_step q y (mv_ge l) n
        refine (ih _ (.single st.goes) (c.next p l n) ?_ (child c v p l q n)).trans_lt
          (Table.step_lt st.goes)
        have diff : f x - f a = x-a := by have := p.left; unfold mv; split_ifs <;> omega
        rw [term_n,term_n,border,border,diff]; omega
      exact (lt_wt (term_step p z l n)).trans ((ih _ (q.desc y) c
        (by rw [Peak.down_n];omega) (misaligned c v p l z q align)).trans_lt (desc_lt (q.desc y)))

end Maps

theorem own_or_lt {k : ℕ} (v : A h i j) : (∃ b, h = bare i b) ∨ h < bare i k := by
  rcases (loc v).atCol with y|⟨P,u,rfl,z⟩
  · exact .inr (Addr.lt_tip (valid y) ((Addr.size_eq (pos y)).trans_le (lt y)) (Addr.lt_sky (pos y)) k)
  rcases z with rfl|z
  · exact .inl ⟨_,rfl⟩
  exact .inr ((Addr.tip_lt _ _ _).trans (Addr.lt_tip (valid z)
    ((Addr.size_eq (pos z)).trans_le (lt z)) (Addr.lt_sky (pos z)) k))

theorem less_bare {k : ℕ} (v : A h i j) (z : h < bare i (k+1)) : h ≤ bare i k := by
  rcases own_or_lt (k:=k) v with ⟨b,rfl⟩|s
  · exact (bare_mono _).monotone (Nat.le_of_lt_succ ((bare_mono _).lt_iff_lt.mp z))
  exact s.le

variable {k : ℕ}
theorem down_bare (p : A.Peak (a+1) (bare a (k+1)) a) : p.down (bare a k) a (a+1) := by
  exact p.edge_iff.mpr ⟨Loc.head _ _ _,(bare_mono _).lt_iff_lt.mpr (Nat.lt_succ_self _)⟩

theorem diag_top (p : A.Peak (a+1) (bare a (k+1)) a) (v : term p n h i j) (l : a ≤ i) :
    h ≤ bare i k := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have z := lt v
    have w := bound v
    rw [term_n,border,Nat.add_sub_cancel_left,Nat.mul_one] at w
    let r := j-(a+1)
    have r0 : r ≤ n := by unfold r; omega
    have t := (tiles p n).block r r0
    rw [Nat.add_sub_cancel_left,Nat.mul_one] at t
    have eq : OneY.Normalization.push a r (a+1) = j := by rw [push_right (Nat.le_succ _)];unfold r;omega
    have y := (take_bit.mp v).2
    rw [← eq] at y
    have o : Group (OneY.Normalization.push a r) a i := by
      refine ⟨by rw [push_at];unfold r;omega,fun ⦃m⦄ u => ?_⟩
      rw [push_left u];omega
    obtain ⟨u,g,b,s⟩ := t.back (Nat.lt_succ_self _) (Nat.lt_succ_self a) o y
    rcases u with ⟨rfl,_⟩|u
    · exact s.trans ((shiftMono a r).monotone (less_bare (p.right_iff le_rfl |>.mp b).1
        (p.right_iff le_rfl |>.mp b).2))
    have q : OneY.Normalization.push a r a < j := (t.strict (Nat.lt_succ_self _)).trans_eq eq
    exact ih _ q (take_bit.mpr ⟨q.trans ((take_bit.mp v).1),u⟩)

theorem diag_succ (p : A.Peak 1 (bare 0 (k+1)) 0) (n : ℕ) (t : i < n) :
    term p n (bare i k) i (i+1) := by
  have u := ((tiles p n).block i t.le).carry (Nat.lt_succ_self _) (down_bare p)
  apply take_bit.mpr
  refine ⟨by simp [border]; omega,?_⟩
  simpa [bare,Addr.map,OneY.Normalization.push,Nat.add_comm] using u

theorem diag_all (p : A.Peak 1 (bare 0 (k+1)) 0) (z : i < j) (t : j ≤ n) :
    term p n (bare i k) i j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (Nat.le_of_lt_succ z).eq_or_lt with rfl|l
    · exact diag_succ p n t
    exact Table.trans (ih l (by omega)) (diag_succ p n t) (Addr.tip_left _ l _ _).le

theorem diag_transfer (p : A.Peak 1 (bare 0 (k+1)) 0) (n : ℕ) (w : B.n = n+1)
    (c : Cross B d d) (b : ∀ {g i j}, d ≤ i → B g i j → g ≤ bare i k) :
    wt d B ≤ (term p n).rho := by
  have f : ∀ {i}, d ≤ i → mv d d i = i := by intro i t;unfold mv;split <;> omega
  have eq {h i j} (s : d ≤ i) (v : B h i j) : h.map (mv d d) = h := by
    apply Eq.trans _ (Addr.map_id h)
    exact c.mapEq (by intro h _;simp [mv,h]) (fun _ t => f t) s v
  apply Maps.global_bound c (by simp [w,border,Nat.add_comm])
  intro h i j l t u
  induction j using Nat.strongRecOn generalizing h i with
  | ind j ih =>
    have y := lt u
    have pre : Maps d d B (term p n) j := fun ⦃_ _ _⦄ s r z => ih _ r s (r.trans t) z
    have r : Loc (term p n) i h := by
      rcases lt_or_ge h.q d with v|v
      · have a := (c v (l.trans y.le) (root u)).1
        rw [a]
        exact Loc.of_bit (lower (diag_all p (show 0 < i by omega) (by omega))
          (Loc.head _ _ _) ((bare_mono _).monotone (Nat.zero_le _)))
      have q := Maps.atLoc c pre l u v
      rwa [eq l u,f l] at q
    rw [eq l u,f l,f (l.trans y.le)]
    exact lower (diag_all p y (by omega)) r (b l u)

end
end R5Series
