import R5SeriesCompare
import ScalePeriod

/-! 去掉第一个块后，余下活动段与前一个孩子的全部活动段等秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {d e x a n i j b : ℕ} {h g : Addr}

theorem mv_slide (c : Cross A d e) (v : A h i j) (s : d ≤ i) (l : d ≤ e) :
    h.map (mv d e) = h.map (push d (e-d)) := by
  apply c.mapEq _ _ s v
  · intro u _; simp [mv,push,u]
  intro k y
  rw [push_right y]; unfold mv; split <;> omega

theorem mv_slide_rev (c : Cross A e d) (v : A h i j) (s : e ≤ i) (l : d ≤ e) :
    (h.map (mv e d)).map (push d (e-d)) = h := by
  rw [Addr.map_map]
  apply Eq.trans _ (Addr.map_id h)
  apply c.mapEq _ _ s v
  · intro u t; simp [mv,push,u,t]
  intro k y
  simp only [Function.comp_apply,push_right (mv_ge y),id_eq]; unfold mv; split <;> omega

theorem mv_shift {a x i : ℕ} (l : a ≤ x) (s : a ≤ i) : mv a x i = push a (x-a) i := by
  rw [push_right s]; unfold mv; split <;> omega

theorem mv_unshift {a x i : ℕ} (l : a ≤ x) (s : x ≤ i) : push a (x-a) (mv x a i) = i := by
  rw [← mv_shift l (mv_ge s),mv_cancel s]

theorem periodic (p : A.Peak x h a) (n : ℕ) :
    Slide (term p n) (term p (n+1)) a (x-a) (term p n).n := by
  have b := (tiles p (n+1)).period p.left (j:=n) Nat.one_pos le_rfl
  rw [one_mul] at b
  rw [term_n]
  have c : Same (term p n) (output p (n+1)) (border x a n) := by
    rw [← term_head p n]
    exact (take_same _ _).trans ((take_same _ _).restrict (border_mono _ _ (Nat.le_succ _)))
  apply ((b.restrict (Nat.le_succ _)).source c).target (take_same _ _).symm
  intro j l
  unfold push border at *; rw [Nat.succ_mul]; split <;> omega

theorem first_link (p : A.Peak x h a) (t : x ≤ j) (l : i < x)
    (u : term p (n+1) g i j) (s : a ≤ i) : p.down g i x := by
  have w := bound u
  rw [term_n,border,Nat.succ_mul] at w
  have y := p.left
  have j' : j-(x-a) < (term p n).n := by rw [term_n,border]; omega
  have eq : push a (x-a) (j-(x-a)) = j := by rw [push_right (by omega)]; omega
  have z : term p (n+1) g i x := by
    rcases t.eq_or_lt with rfl|t
    · exact u
    have o : Group (push a (x-a)) a i := by
      refine ⟨by rw [push_at]; omega,fun ⦃k⦄ r => ?_⟩
      rw [push_left r]; omega
    rw [← eq] at u
    have v := ((periodic p n).back j' (by omega : a < j-(x-a)) o u).1
    rw [push_at,Nat.add_sub_of_le y.le] at v
    exact v.resolve_left (fun t => l.ne t.1)
  exact ((tiles p _).start (Nat.lt_succ_self x)).mp (take_bit.mp z).2

theorem shift_rank (p : A.Peak x h a) (n : ℕ) (c : Cross A a 1)
    (z : ∀ {g i}, a ≤ i → p.down g i x → g = G ∧ 0 < a) :
    wt x (term p (n+1)) = wt a (term p n) := by
  have l := p.left
  have c' : Cross (term p n) a x := fun ⦃_ _ _⦄ u v y =>
    ⟨(c.next p le_rfl n u v y).1,Nat.zero_lt_of_lt l⟩
  have q : Cross (term p (n+1)) x a := by
    intro g i j u v y
    rcases lt_or_ge i a with b|b
    · exact ⟨(c.next p le_rfl _ b (l.le.trans v) y).1,Nat.zero_lt_of_lt b⟩
    exact z b (first_link p v u y b)
  symm
  apply shifted c' q
  · rw [term_n,term_n,border,border,Nat.succ_mul]; omega
  · intro g i j s b y
    rw [mv_shift l.le s,mv_shift l.le (s.trans (lt y).le),mv_slide c' y s l.le]
    exact (periodic p n).carry b y
  intro g i j s b y
  have t := s.trans (lt y).le
  apply (periodic p n).reflect
  · rw [term_n] at b ⊢; unfold border at *; rw [Nat.succ_mul] at b; unfold mv; split <;> omega
  rw [mv_unshift l.le s,mv_unshift l.le t,mv_slide_rev q y s l.le]
  exact y

end
end R5Series
