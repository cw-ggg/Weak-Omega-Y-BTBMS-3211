import R5ZLetterDomain

/-! ScaleRegular 的周期证明限制至正根。后移回拉时使用 a ≥ 1。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.Letter
open OmegaY.Normalization.Scale Table R5Series
open OneY.Normalization (push)
open R5Z.Failure (Local)
variable {A F : Table} {a r d j m x n L : ℕ} {P : Addr}

theorem trim (h : Local A 1) (n : Nat) : Local (A.take n) 1 := by
  intro r d j l z
  have w := z.bound_end
  rw [take_n] at w
  exact h l (z.change ((take_same _ _).symm.restrict (by omega)))

theorem before (hr : 1 ≤ r) (h : Over A r d j) (p : Peak F m P a) (s : Same A p.down (m+1)) (o : Local F 1)
    (l : r+d < m) : False := by
  have z := (s.restrict (Nat.le_succ _)).trans p.down_same
  have dp := h.width
  rcases Nat.lt_trichotomy (j+d) m with u|u|u
  · exact o hr (h.change (z.symm.restrict u))
  · subst m
    obtain ⟨B,t,v,e⟩ := h.failed
    have e' := e.trans (s.symm.short p.lt_down)
    exact o hr (show Over F r d j from
      ⟨dp,h.start,B,t.source (z.symm.restrict (by omega)),v.trans z,e'⟩)
  · have b := h.prior.restrict (show m-d+1 ≤ j by omega)
    have eq : m-d+d = m := by omega
    have q : Short A m F m m := s.symm.short p.lt_down
    exact o hr (show Over F r d (m-d) from
      ⟨dp,by omega,A,b.source (z.symm.restrict (by omega)),by rwa [eq],by rwa [eq]⟩)

theorem repeat_ok (ha : 1 ≤ a) (p : Peak F m P a) (eqm : a+L = m) (v : Local F 1) (o : Ordered F)
    (s : Same A p.down (m+1)) (l : 0 < L)
    (t : Slide A A a L (n-L)) (w : A.n ≤ n) : Local A 1 := by
  subst m
  suffices ∀ i r d j, j+d = i → 1 ≤ r → Over A r d j → False from
    fun ⦃r d j⦄ l h => this _ r d j rfl l h
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro r d j eq hr h
    have start := h.start
    have last := h.bound_end
    rcases Nat.lt_or_ge (r+d) (a+L) with g|g
    · exact before hr h p s v g
    have u := t.restrict (by omega : j+d-L+1 ≤ n-L)
    rcases Nat.lt_or_ge r (a+L) with b|b
    · rcases Nat.lt_or_ge a r with e|e
      · exact h.middle p o s e b g u
      rcases Nat.eq_or_lt_of_le (by omega : L ≤ d) with f|f
      · have er : r = a := by omega
        subst r;subst d
        exact h.impossible (by rw [Nat.add_sub_cancel] at u;exact u)
      have h' : Over A r (d-L+L) j := by rwa [Nat.sub_add_cancel (by omega : L ≤ d)]
      have z := h'.earlier e (by omega) (by omega) (by
        rw [show j+(d-L)+1 = j+d-L+1 by omega];exact u)
      exact ih _ (by omega : j+(d-L) < i) _ _ _ rfl (by omega) z
    have h' : Over A (r-L+L) d (j-L+L) := by
      rwa [Nat.sub_add_cancel (by omega : L ≤ r),Nat.sub_add_cancel (by omega : L ≤ j)]
    have z := h'.later (by omega : a ≤ r-L) (by
      rw [show j-L+d+1 = j+d-L+1 by omega];exact u)
    exact ih _ (by omega : j-L+d < i) _ _ _ rfl (by omega) z

theorem tile_ok (ha : 1 ≤ a) (p : Peak F m P a) (v : Local F 1) (o : Ordered F)
    (t : Tiles p.down A a m n) (w : border m a n ≤ A.n) :
    Local (A.take (border m a n)) 1 := by
  cases n with
  | zero =>
    have l := Nat.le_of_lt (bound p.bit)
    simp only [border,Nat.zero_mul,Nat.add_zero] at w ⊢
    rw [((t.start.restrict (Nat.le_succ _)).trans p.down_same).cuts w (by omega)]
    exact trim v _
  | succ n =>
    have l := p.left
    have d := t.period l (Nat.succ_pos 0) (Nat.le_refl (n+1))
    rw [Nat.one_mul] at d
    have e : border m a (n+1) = border m a n+(m-a) := by
      unfold border;rw [Nat.succ_mul];omega
    have s : Same (A.take (border m a (n+1))) A (border m a (n+1)) := take_same _ _
    have c : a+(m-a) = m := by omega
    apply repeat_ok ha p c v o _ (Nat.sub_pos_of_lt l) (n:=border m a (n+1)) _ (Nat.min_le_left _ _)
    · exact (s.restrict (by have := border_ge m a n;omega)).trans t.start
    · rw [show border m a (n+1)-(m-a) = border m a n by omega]
      apply ((d.restrict (Nat.le_succ _)).source (s.restrict (by omega))).target s.symm
      intro i g
      unfold push;split <;> omega

theorem term_valid (u : Domain A) (p : A.Peak x P a) (l : 1 ≤ a) (n : ℕ) :
    Local (term p n) 1 := tile_ok l p u.valid u.ordered (tiles p n) (by rw [size_out];omega)
end R5Z.Letter
