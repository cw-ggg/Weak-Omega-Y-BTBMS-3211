import R5ZChainArms

/-! 弱表列序与同根末端的区间性质。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainNested
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series R5ZChainArms
open OneY.Normalization (push)
variable {A B : Table} {h g : Addr} {r t u i j a x n k : ℕ}

abbrev H (r : ℕ) := bare r 1
abbrev I := branchAt
abbrev Up (A : Table) (r t : ℕ) := A (H r) r t
abbrev Row (A : Table) (r j t : ℕ) := A (I r t) t j
def Mark (A : Table) (r j t : ℕ) := ∃ u, A (H r) t u ∧ A.BelowCol u j

structure Sources (A : Table) : Prop where
  layer : Layer A
  ord : A.Ordered
  cap : ∀ ⦃r i j g⦄, 4 ≤ r → Up A r i → A g i j → g ≤ H r
  sink : ∀ ⦃r t u i g⦄, 4 ≤ r → r < t → A (H r) t u → A g u i → g = G

structure Good (A : Table) : Prop extends Sources A where
  leaf : ∀ ⦃r t u i g⦄, 4 ≤ r → r < t → A (H r) t u → A g i u → i ≤ t

theorem row_up (b : A (I r t) i j) : Up A r t :=
  (loc b).prefix.resolve_left (by intro e;cases e)

theorem row_ge (o : Layer A) (b : A (I r t) i j) (z : 4 ≤ j) : 4 ≤ r := by
  rcases o.kinds z b with y|⟨_,_,y⟩|⟨_,_,y⟩|⟨_,_,l,_,y⟩ <;>
    simp [I,branchAt,bare,G] at y
  obtain ⟨rfl,_⟩ := y;exact l

theorem tip_top (m : r < a) (v : h.Valid) (s : h.size ≤ a+1) (l : h < H r) : h ≤ I r a := by
  rcases s.eq_or_lt with e|e
  · cases h with
    | sky => exact (Nat.succ_ne_zero _ e.symm).elim
    | tip P b d =>
      obtain rfl : b = a := Nat.succ.inj e
      rcases lt_trichotomy P (H r) with f|f|f
      · exact (Addr.tip_lt ..).le.trans (Addr.lt_tip v.1 v.2.1 f _).le
      · subst P
        have y : d < 1 := v.2.2
        rw [show d = 0 by omega]
      exact ((Addr.lt_tip (by exact ⟨trivial,Nat.zero_le _,trivial⟩ : (H r).Valid) m f d).asymm l).elim
  exact (Addr.lt_tip v (Nat.le_of_lt_succ e) l _).le

theorem Good.at_top (o : Good A) (l : 4 ≤ r) (u : Up A r a) (q : A.Peak x h a)
    (e : I r a < h) : h = H r :=
  (o.cap l u q.bit).eq_or_lt.resolve_right fun y => e.not_ge (tip_top (Table.lt u) (valid q.bit) (loc q.bit).size y)

theorem Sources.no_high (o : Sources A) (d : 4 ≤ a) (q : A.Peak x h a) (l : 4 ≤ r)
    (v : a ≤ t) (b : q.down (H r) t x) : False := by
  obtain ⟨z,y⟩ := (q.right_iff v).mp b
  by_cases e : r < a
  · have w : Up A r a := (Table.branch q.bit e y.le).mp (Table.root z)
    exact y.not_ge (o.cap l w q.bit)
  exact y.not_ge ((o.layer.all d q.bit).trans (by
    rcases (le_of_not_gt e).eq_or_lt with rfl|w
    · exact le_rfl
    exact (Addr.tip_left .sky w 1 1).le))

theorem interval (o : A.Ordered) (p : A (H r) t x)
    (y : t < j) (z : j < x) : A (H r) t j ∨ Mark A r j t := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases b : A (H r) t j
    · exact .inl b
    obtain ⟨i,g,f,m,w,_⟩ := o z y p b
    rcases ih i m f (m.trans z) with c|⟨u,c,v⟩
    · exact .inr ⟨_,c,g,w⟩
    exact .inr ⟨_,c,v.trans ⟨g,w⟩⟩

theorem Good.trim (o : Good A) (x : ℕ) : Good (A.take x) := by
  refine ⟨⟨o.layer.trim _,o.ord.take _,?_,?_⟩,?_⟩
  · intro r i j g l u b;exact o.cap l (take_bit.mp u).2 (take_bit.mp b).2
  · intro r t u i g l d p b;exact o.sink l d (take_bit.mp p).2 (take_bit.mp b).2
  intro r t u i g l d p b;exact o.leaf l d (take_bit.mp p).2 (take_bit.mp b).2
end R5ZChainNested
