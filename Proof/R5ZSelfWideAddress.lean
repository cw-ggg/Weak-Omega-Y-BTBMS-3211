import R5ZSelfWideNative
/-! 将每个正下标 gate 的所有周期上的窗口落实到相同的普通尾。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZSelfWide
open R5ZSelfRank (Local dst)
open R5ZSelfWindow (ruler)
open R5ZSelfReverse (slim gate Ext Ticket pick screen send pick_send interval)
open R5ZSelfPeak (row calibration)
open R5TriProbe (R position)
open R5WReselectReview (Cut)
open OneY.Normalization (rank)
open Ordinal
noncomputable section
variable {n i m : ℕ}
attribute [local instance] R5WEqualityWindow.orderF

theorem realize {a : O} {x : Cut} (h : a < R x) : ∃ y : Cut, R y = a := by
  obtain ⟨y,e⟩ := typein_surj R5WReselectReview.below (h.trans ((position x).trans_lt
    (typein_lt_type R5WReselectReview.below x)))
  rw [←position] at e;exact ⟨_,e⟩

theorem tail_exists (i : ℕ) : ∃! t : Cut, Local t (OmegaY.PTO.child ruler i) := by
  have h := (R5ZSelfReverse.branch i).trans_le R5ZSelfPeak.upper
  obtain ⟨t,e⟩ := realize h
  have l := (e.trans_lt h).trans (R5ZSelfRank.shortBound.trans (R5Global.Layers.Eps.ltJ _))
  have p : 0 < R t := (omega0_pos.trans (omega_small (row_fixed i))).trans_eq e.symm
  have a : Local t (OmegaY.PTO.child ruler i) := R5Global.Layers.Beyond.inner_of
    ⟨_,_,rfl,p,by rw [calibration,e,row_fixed]⟩ l
  refine ⟨t,a,fun y b => ?_⟩
  apply R5Series.Figure.Gate.Anchor.eq_rank
  exact (isNormal_opow one_lt_omega0).strictMono.injective
    ((isNormal_mul_right (R5Series.Figure.Gate.root_positive 0)).strictMono.injective
      (b.1.1.info.2.symm.trans a.1.1.info.2))

def tail (i : ℕ) := (tail_exists i).choose

theorem tail_local (i : ℕ) : Local (tail i) (OmegaY.PTO.child ruler i) := (tail_exists i).choose_spec.1

theorem tail_rank (i : ℕ) : R (tail i) = rank (row i) := by
  apply (isNormal_opow one_lt_omega0).strictMono.injective
  apply (isNormal_mul_right (R5Series.Figure.Gate.root_positive 0)).strictMono.injective
  dsimp only
  rw [←(tail_local i).1.1.info.2,calibration,row_fixed]

theorem origin_bound (n m : ℕ) : A n ≤ R (origin n m) := (origin_inc n).monotone (Nat.zero_le m)

theorem origin_fixed (n m : ℕ) : ω ^ R (origin (n+1) m) = R (origin (n+1) m) := by
  cases m with
  | zero => exact slim_fixed _
  | succ m => exact post_fixed n m

theorem join (n m : ℕ) {x : Cut} (h : R x ≤ A (n+1)) : ∃ y : Cut,
    y.val.val = R5Global.plus (origin (n+1) m).val.val x.val.val ∧ R y = R (origin (n+1) m) + R x := by
  have p := origin_fixed n m
  obtain ⟨z,a⟩ := R5Global.Ordinary.clean_room ((R5ZFan.strong _).mpr (.inr p)).1
  have b := (isNormal_mul_right (omega0_pos.trans (omega_small p))).strictMono one_lt_omega0
  rw [mul_one] at b
  exact a.add (((h.trans (origin_bound _ _)).trans_lt b).trans_eq a.rank.symm)

theorem cutoff (h : rank (row i) ≤ A (n+1)) (m : ℕ) :
    R (origin (n+1) m) + rank (row i) < R (origin (n+1) (m+1)) := by
  have l := origin_inc (n+1) (Nat.lt_succ_self m)
  exact add_small (origin_fixed _ _) l ((h.trans (origin_bound _ m)).trans_lt l)

theorem attach (h : rank (row i) ≤ A (n+1)) (m : ℕ) {x : Cut} (l : R x < rank (row i)) :
    ∃ y : Cut, y.val.val = R5Global.plus (origin (n+1) m).val.val x.val.val ∧
    R y = R (origin (n+1) m) + R x ∧ Ext (n+1) y ∧ Near (n+1) i y := by
  obtain ⟨y,e,r⟩ := join n m (l.le.trans h)
  have a := (self_le_add_right _ (R x)).trans_eq r.symm
  have b := r.trans_lt (add_lt_add_right l _)
  exact ⟨y,e,r,interval.mpr ⟨(origin_bound _ _).trans a,
    (b.trans (cutoff h m)).trans (interval.mp (origin_in _ _)).2⟩,m,a,b⟩

theorem suffix (h : rank (row i) ≤ A (n+1)) (y : Cut) : Near (n+1) i y ↔
    ∃ (m : ℕ) (x : Cut), x.val.val < (tail i).val.val ∧
      y.val.val = R5Global.plus (origin (n+1) m).val.val x.val.val := by
  simp only [←R5TriProbe.compare,tail_rank]
  constructor
  · rintro ⟨m,a,b⟩
    have e := Ordinal.add_sub_cancel_of_le a
    have l := (add_lt_add_iff_left _).mp (e.trans_lt b)
    obtain ⟨x,r⟩ := realize ((l.trans_le h).trans (R5ZSelfReverse.space _))
    obtain ⟨t,v,g,_⟩ := attach h m (r.trans_lt l)
    rw [r,e] at g
    exact ⟨m,x,r.trans_lt l,by rw [←R5Series.Figure.Gate.Anchor.eq_rank g];exact v⟩
  rintro ⟨m,x,l,f⟩
  obtain ⟨t,e,_,_,p⟩ := attach h m l
  rwa [show y = t from Subtype.ext (Subtype.ext (f.trans e.symm))]
end
end R5ZSelfWide
