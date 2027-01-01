import R5ZSelfWideOrder
/-! §1.3 更宽真支上的无条件反向子族。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZSelfWide
open R5ZSelfReverse (slim gate Ext Tracks pick send pick_send interval squeezed)
open R5ZSelfPeak (row)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open OneY.Normalization (rank)
open Ordinal
noncomputable section
variable {k j : ℕ}

theorem positive (h : k+1 < j) :
    Tracks (prior (k+4) (k+1)) (k+4) (row j) ∧
    type (prior (k+4) (k+1)) = rank (row (k+1)) * ω ∧
    type (prior (k+4) (k+1)) < rank (row j) := by
  have t := exact_order (n:=k+3) (squeezed (k+1))
  exact ⟨native _ h,t,t.trans_lt (mul_small (row_fixed _) (row_inc h) (omega_small (row_fixed _)))⟩

theorem on_forest (k : ℕ) (y : Cut) : Near (k+4) (k+1) y ↔
    ∃ (m : ℕ) (x : Cut), x.val.val < (tail (k+1)).val.val ∧
      y.val.val = R5Global.plus (origin (k+4) m).val.val x.val.val :=
  suffix (n:=k+3) (squeezed (k+1)) y

theorem wider (h : k+1 < j) (d : ℕ) : Tracks (earlier (k+2) d) (k+4) (row j) :=
  route _ _ (by omega)

theorem explicit_tail (k m t : ℕ) (x : Cut) (a : x.val.val ≤ (R5ZSelfWindow.insert 0 t).2) :
    ∃ y : Cut, y.val.val = R5Global.plus (origin (k+4) m).val.val x.val.val ∧
      R y = R (origin (k+4) m) + R x ∧ Ext (k+4) y ∧ Near (k+4) (k+1) y := by
  rw [←step_raw,←not_lt,←R5TriProbe.compare,not_lt] at a
  exact attach (n:=k+3) (squeezed _) _ (a.trans_lt ((before_zero _).trans (row_inc (Nat.succ_pos _))))

theorem cofinal_records (n i : ℕ) {a : O} (h : a < R (gate n)) :
    ∃ u : Window n i, a < R (pick u.val) := by
  rw [←cofinal] at h
  obtain ⟨m,l⟩ := Ordinal.lt_iSup_iff.mp h
  have e := origin_in n (m+1)
  have z : Near n i (origin n (m+1)) :=
    ⟨m+1,le_rfl,lt_add_of_pos_right _ (omega0_pos.trans (omega_small (row_fixed i)))⟩
  have q := pick_send _ e
  exact ⟨⟨send _ e,q.symm ▸ z⟩,l.trans_eq (congrArg R q.symm)⟩

theorem unfilled (k m : ℕ) : ∃ y : Cut,
    R5PointAnchor.code y = (R5PointAnchor.code (post (k+4) m)).snoc (R5PointAnchor.bare 1) ∧
    Ext (k+4) y ∧ ¬ Near (k+4) (k+1) y ∧ ∀ d r, ¬ member (k+2) d r y := by
  let n := k+4
  let x := post n m
  have f : ω ^ R x = R x := post_fixed (k+3) m
  obtain ⟨y,g⟩ := R5Global.Ordinary.clean_room ((R5ZFan.strong x).mpr (.inr f)).1
  have u : R x < R y := by
    have p := (isNormal_mul_right (omega0_pos.trans (omega_small f))).strictMono one_lt_omega0
    rw [mul_one,←g.rank] at p;exact p
  have b : R y < R (post n (m+1)) := by
    rw [g.rank]
    exact mul_small (post_fixed _ _) (post_inc _ (Nat.lt_succ_self _)) (omega_small (post_fixed _ _))
  have z {a c : O} (p : a ≤ R x) (q : c ≤ R x) : a+c < R y := by
    rw [g.rank]
    exact (add_le_add p q).trans_lt (sum_small (u.trans_eq g.rank))
  refine ⟨y,g.extra,interval.mpr ⟨((post_lower _ _).trans u).le,b.trans (post_upper _ _)⟩,?_,?_⟩
  · rintro ⟨r,a,c⟩
    have v : r < m+2 := (origin_inc n).lt_iff_lt.mp (a.trans_lt b)
    exact c.not_ge (z ((origin_inc n).monotone (show r ≤ m+1 by omega))
      ((squeezed (k+1)).trans (post_lower n m).le)).le
  intro d r h
  obtain ⟨a,c⟩ := (member_iff _).mp h
  have v := (post_inc n).lt_iff_lt.mp (a.trans_lt b)
  exact c.not_ge (z ((post_inc n).monotone (Nat.le_of_lt_succ v))
    ((base_lt _ _ _).le.trans ((post_inc n).monotone (Nat.zero_le _)))).le
end
end R5ZSelfWide
