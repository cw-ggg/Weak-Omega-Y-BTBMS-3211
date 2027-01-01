import R5ZFeeGreater
/-! 第二判别位。首枚副列的第一后裔只要在任何不早于本父的格上超过一裸，就在本父取到 B。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {x y i j m f : ℕ} {g h H P : Addr}

theorem second_over (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 f) (p : Issuer A f m h)
    (copy : records A (f+1) = mirror f m h) (u : A ground (f+1) (f+2)) (t : m ≤ i)
    (v : A g i (f+2)) (y : ground < g) : A secondRow m (f+2) := by
  have atF := (s.supplied o z p.last.paid.1 (s.positive o p.last.paid.1 p.positive).1).1
  have base := (mirror_low copy).bit
  obtain ⟨_,k,_⟩ := (mirror_iff p).mp copy
  have atNext := Table.lower k.endAt.paid.1 (Table.loc atF) (s.positive o k.endAt.paid.1 k.positive).1.le
  have c := s.second_floor o v y
  rcases t.eq_or_lt with rfl|t
  · exact Table.lower v (Table.loc atF) c
  rcases (Nat.lt_succ_iff.mp (Table.lt v)).eq_or_lt with rfl|t'
  · exact Table.trans atNext v c
  rcases (Nat.lt_succ_iff.mp t').eq_or_lt with rfl|a
  · exact Table.trans atF v c
  have l := Table.lower v ((Table.localize (g:=ground) v (Nat.zero_le i) y.le).mpr (Table.root u)) y.le
  exact (t.not_ge (p.direct.2 ⟨_,(Table.branch base a le_rfl).mp ((Table.branch u t' le_rfl).mp l)⟩)).elim

theorem second_gate (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 f) (p : Issuer A f m h)
    (copy : records A (f+1) = mirror f m h) :
    ¬ records A (f+2) < signal (f+1) m ↔ A ground (f+1) (f+2) ∧ A secondRow m (f+2) := by
  have t := p.direct.1.left.trans (Nat.lt_succ_self _)
  constructor
  · intro n
    have u : A ground (f+1) (f+2) := by
      by_contra v
      apply n
      cases e : records A (f+2) with
      | nil => exact List.Lex.nil
      | cons a V =>
        have y := ((has a).mp (by rw [e];exact List.mem_cons_self)).bit
        apply List.Lex.rel
        apply Prod.Lex.lt_iff.mpr
        left
        exact (Nat.lt_succ_iff.mp (Table.lt y)).lt_of_ne fun l => v (Table.lower
          (l ▸ y : A (ofLex a).2 (f+1) (f+2)) (Table.dest (mirror_low copy).bit) (ground_le (Table.valid y)))
    refine ⟨u,of_not_not fun b => n (signal_small t.le ?_)⟩
    intro i g l y
    exact le_of_not_gt fun e => b (second_over s o z p copy u l y e)
  exact fun ⟨u,b⟩ y => first_lt.not_ge (signal_open u t y le_rfl b)

theorem after_limit (A : Table) (f m : ℕ) (h : Addr) :
    ¬ after A f < limit f m h ↔ mirror f m h < records A (f+1) ∨
      records A (f+1) = mirror f m h ∧ ¬ records A (f+2) < signal (f+1) m := by
  have miss : ∀ i, A.n ≤ i → records A i = [] := fun _ l =>
    List.eq_nil_iff_forall_not_mem.mpr fun _ y => l.not_gt (Table.bound ((has _).mp y).bit)
  by_cases y : f+1 < A.n
  · by_cases w : f+2 < A.n
    · rw [test_two w,not_or,not_and_or,not_lt]
      rcases lt_trichotomy (mirror f m h) (records A (f+1)) with u|u|u
      · simp [u.le,u.ne',u]
      · rw [u];simp
      simp [u.ne,u.not_ge,u.not_gt]
    have n : after A (f+1) = [] := List.length_eq_zero_iff.mp (by rw [after_len];omega)
    rw [after_cons y,n,miss _ (by omega : A.n ≤ f+2),limit,List.cons_lt_cons_iff]
    simp only [List.nil_lt_cons,and_true,signal,not_true_eq_false,and_false,or_false]
    exact not_le.symm.trans (by rw [le_iff_lt_or_eq]) |>.symm
  have n : after A f = [] := List.length_eq_zero_iff.mp (by rw [after_len];omega)
  rw [n,miss _ (by omega : A.n ≤ f+1)];simp [limit,mirror]
end
end R5Z.Fee.Pieces
