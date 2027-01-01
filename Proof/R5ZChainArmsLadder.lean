import R5ZChainArmsLaunch

/-! 第二重指标增加时，末列在同一父列带有任意长的内行区间。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain (hi)
open R5ZChain.HZY.Zero (arm arm_size tip)
open OneY.Normalization (push)
variable {A : Table} {h : Addr} {r t i j a x m : ℕ}

abbrev Ladder (A : Table) (i : ℕ) := ∀ t, 5 ≤ t → t ≤ i → A (branchAt 4 t) i (i+1)

theorem ladder (m : ℕ) : Ladder (board (point 0 (m+1))) (5+m) := by
  rw [point,R5Series.native _ (by rw [arm_size]) (tip 0)]
  induction m with
  | zero =>
    intro t l u;obtain rfl : t = 5 := by omega
    have z := (tip 0).bit
    have b : (board (arm 0)) (branchAt 4 5) 5 6 :=
      Table.lower z (Loc.after (base_peak 0).bit (by decide : 0 < 1)) (Addr.tip_lt ..).le
    exact take_bit.mpr ⟨by decide,((tiles (tip 0) 1).start (by decide : 6 < 7)).mpr
      (((tip 0).right_iff le_rfl).mpr ⟨b,Addr.tip_lt ..⟩)⟩
  | succ m ih =>
    have v := ih (5+m) (by omega) le_rfl
    have e := (periodic (tip 0) (m+1)).carry (Table.bound v) v
    have z : term (tip 0) (m+1+1) (branchAt 4 (5+m+1)) (5+m+1) (5+m+1+1) := by
      change term _ _ (branchAt (push 5 1 4) (push 5 1 (5+m))) (push 5 1 (5+m)) (push 5 1 (5+m+1)) at e
      rw [push_left (by decide),push_right (by omega),push_right (by omega)] at e;exact e
    intro t l u
    rcases u.eq_or_lt with rfl|u
    · exact z
    have o := ih t l (by omega)
    rw [← term_head (tip 0) (m+1)] at o
    exact Table.lower z (dest (take_bit.mp o).2) (Addr.tip_left _ u _ _).le

theorem under_tip (v : h.Valid) (s : h.size ≤ t+1) (u : h < hi 0) (l : 5 ≤ t) :
    h ≤ branchAt 4 t := by
  rcases s.eq_or_lt with d|d
  · cases h with
    | sky => exact (Nat.ne_of_lt (by change 0 < t+1;omega)) d |>.elim
    | tip P r e =>
      obtain rfl : r = t := Nat.succ.inj d
      rcases lt_trichotomy P (hi 0) with f|f|f
      · exact (Addr.tip_lt ..).le.trans (Addr.lt_tip v.1 v.2.1 f _).le
      · subst P
        have a : e < 1 := v.2.2
        rw [show e = 0 by omega]
      exact ((Addr.lt_tip (by exact ⟨trivial,Nat.zero_le _,trivial⟩ : (hi 0).Valid)
        (show (hi 0).size ≤ r from l) f e).asymm u).elim
  exact (Addr.lt_tip v (Nat.le_of_lt_succ d) u _).le

theorem next_tip (v : Kind h) (l : 5 ≤ t) (u : h < branchAt 4 (t+1)) : h ≤ branchAt 4 t := by
  have b : bare 4 0 < branchAt 4 t := Addr.lt_tip (by exact ⟨trivial,Nat.zero_le _,trivial⟩)
    l (bare_mono 4 (by decide : 0 < 1)) 0
  have y : h < bare 4 1 := u.trans (Addr.tip_lt ..)
  have p {r d : ℕ} (e : h = bare r d) : h ≤ branchAt 4 t := by
    subst h
    rcases lt_trichotomy r 4 with a|rfl|a
    · exact ((Addr.tip_left .sky a d 0).trans b).le
    · have := (bare_mono 4).lt_iff_lt.mp y;rw [show d = 0 by omega];exact b.le
    exact (y.asymm (Addr.tip_left .sky a 1 d)).elim
  rcases v with e|⟨_,_,e⟩|⟨_,_,e⟩|⟨r,k,m,d,rfl⟩
  · exact p e
  · exact p e
  · exact p e
  obtain rfl|a := m.eq_or_lt
  · have j : k ≤ t := by
      by_contra! q
      rcases (Nat.succ_le_of_lt q).eq_or_lt with f|f
      · exact u.ne (by rw [← f])
      exact u.asymm (Addr.tip_left _ f _ _)
    rcases j.eq_or_lt with rfl|j
    · exact le_rfl
    exact (Addr.tip_left _ j _ _).le
  exact (y.asymm (Addr.lt_tip (by exact ⟨trivial,Nat.zero_le _,trivial⟩)
    (show (bare 4 1).size ≤ k by change 5 ≤ k;omega) (Addr.tip_left _ a 1 1) 0)).elim
end R5ZChainArms
