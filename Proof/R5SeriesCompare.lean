import R5SeriesBands

/-! 局部秩的平移嵌入定理。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
noncomputable section
variable {A B : Table} {d e x a n i j b : ℕ} {h g : Addr}

namespace Maps
local notation "f" => mv d e

theorem misaligned (c : Cross A d e) (v : Maps d e A B A.n)
    (p : A.Peak x h a) (l : d ≤ a) (w : A.n = x+1) (q : B.Peak (f x) g b)
    (off : ¬(h.map f = g ∧ f a = b)) : Maps d e A q.down A.n := by
  intro k i j di y u
  have t := v di y u
  rw [w] at y
  rcases (Nat.le_of_lt_succ y).eq_or_lt with rfl|j0
  · rcases lt_or_ge (f i) b with z|z
    · exact (q.left_iff z).mpr ((branch q.bit z (q.high t).1).mp t)
    refine (q.right_iff z).mpr ⟨t,(q.high t).1.lt_of_ne ?_⟩
    intro r
    have y' := v l p.bound p.bit
    have eq : k = h := (p.high u).1.eq_of_not_lt fun lt =>
      (q.high y').1.not_gt (r.symm.trans_lt ((mv_lt c di u l p.bit).mpr lt))
    subst k
    exact off ⟨r,le_antisymm ((q.high y').2 r)
      (z.trans (le_of_not_gt fun s => ((p.high u).2 rfl).not_gt ((mv_inc l).mp s)))⟩
  exact (q.down_same ((mv_inc (di.trans (lt u).le)).mpr j0)).mpr t

theorem child (c : Cross A d e) (v : Maps d e A B A.n)
    (p : A.Peak x h a) (l : d ≤ a) (q : B.Peak (f x) (h.map f) (f a)) (n : ℕ) :
    Maps d e (term p n) (term q n) (term p n).n := by
  have lx := l.trans p.left.le
  have diff : f x - f a = x-a := by have := p.left; unfold mv; split_ifs <;> omega
  intro g i j s _ y
  obtain ⟨z,u⟩ := take_bit.mp y
  apply take_bit.mpr
  rw [border,diff,← mv_add lx]
  exact ⟨(mv_inc (s.trans (lt u).le)).mpr z,
    pushTerms l p q c (correspond c v p l q) n s (Nat.lt_succ_of_lt z) u⟩

theorem le (c : Cross A d e) (u : Cross B e 1) (w : A.n + e = B.n + d)
    (v : Maps d e A B A.n) : wt d A ≤ wt e B := by
  induction B using Table.wellFounded.transGen.induction generalizing A with
  | h B ih =>
    apply wt_le
    intro C t
    cases t with
    | @take _ x z l =>
      have y : B.n = f x + 1 := by unfold mv; split <;> omega
      refine (ih _ (.single (goes_take y)) (c.take x) (u.take (f x)) ?_ ?_).trans_lt
        (lt_wt (.take y (mv_ge l)))
      · rw [take_n,take_n]; omega
      intro h i j s _ t
      obtain ⟨r,b⟩ := take_bit.mp t
      exact take_bit.mpr ⟨(mv_inc (s.trans (lt b).le)).mpr r, v s (bound b) b⟩
    | @copy _ X x h a n z p l t wide =>
      have lx := l.trans p.left.le
      have y : B.n = f x + 1 := by unfold mv; split <;> omega
      rcases split_last B (f x) with blank|⟨g,b,q⟩
      · exact (blank (v l p.bound p.bit)).elim
      have act := u.active q (mv_ge l) (v l p.bound p.bit)
      rw [term_eq p t wide]
      by_cases align : h.map f = g ∧ f a = b
      · obtain ⟨rfl,rfl⟩ := align
        have st := term_step q y act n
        refine (ih _ (.single st.goes) (c.next p l n) (u.next q act n) ?_ (child c v p l q n)).trans_lt
          (lt_wt st)
        have diff : f x - f a = x-a := by have := p.left; unfold mv; split_ifs <;> omega
        rw [term_n,term_n,border,border,diff]; omega
      have small : wt e q.down < wt e B := by
        have l' : f x+1 ≤ (term q 1).n := by rw [term_n,border,one_mul]; have := q.left; omega
        have eq : (term q 1).take (f x+1) = q.down := take_eq
          (((take_same _ _).restrict (l'.trans_eq (term_n q 1))).trans (tiles q 1).start) l' rfl
        rw [← eq]
        rcases l'.eq_or_lt with same|lt
        · rw [take_long same.ge]; exact lt_wt (term_step q y act 1)
        exact (wt_take (act.trans q.left.le |>.trans (Nat.le_succ _)) lt).trans (lt_wt (term_step q y act 1))
      exact (lt_wt (term_step p z l n)).trans ((ih _ (q.desc y) c (u.down q act)
        (by rw [Peak.down_n];omega) (misaligned c v p l z q align)).trans_lt small)

end Maps

theorem Cross.clean (c : Cross A d e) : Cross A d 1 :=
  fun ⦃_ _ _⦄ u v w => ⟨(c u v w).1,Nat.one_pos⟩

theorem shifted (c : Cross A d e) (u : Cross B e d) (w : A.n+e = B.n+d)
    (v : Maps d e A B A.n) (t : Maps e d B A B.n) : wt d A = wt e B :=
  le_antisymm (Maps.le c u.clean w v) (Maps.le u c.clean w.symm t)
end
end R5Series
