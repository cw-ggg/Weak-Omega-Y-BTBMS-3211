import R5ZFeeStarGap
/-! 由上取确定首低位、可收费的次数界及直接孩子情形。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Z.Failure.FeeStar
open OmegaY.Normalization.Scale Table OY
open OneY.Normalization (push)
variable {A B : Table} {x q d n t : ℕ} {g P G H : Addr} {a b : Row}
local notation "μ" => push q d

structure Bounds (q : ℕ) (P G : Addr) : Prop where
  lower : P.tip q 0 ≤ G
  upper : G < P
  degree : P ≠ .sky → G.deg < P.deg
  parent : P ≠ .sky → 0 < Level G ∧ Level G ≤ P.deg
  band : ∀ t, G < P.tip q (t+1) → G.deg ≤ t
  single : G.q = q → G = P.tip q G.deg

theorem bounds (v : G.Valid) (i : q ≤ G.q) (j : G.q < q+d)
    (r : Round (μ) G (P.tip q 0)) : Bounds q P G := by
  induction G with
  | sky => exact (r.cap.not_gt (Addr.lt_sky (by simp))).elim
  | tip T k w ih =>
    change q ≤ k at i
    change k < q+d at j
    have low (n : ℕ) (l : n < q) : μ n < k := (push_left (d:=d) l).trans_lt (l.trans_le i)
    rcases le_or_gt T.size q with y|y
    · have u : T.permits 0 := by
        rcases eq_or_ne T .sky with e|e
        · rw [e];exact trivial
        exact (Addr.permits_iff e).mpr (Nat.zero_lt_of_lt ((Addr.permits_iff e).mp v.2.2))
      have t := Round.gap (pushMono q d) low (j.trans_eq (push_at q d).symm)
        (show (T.tip q 0).Valid from ⟨v.1,y,u⟩) w
      rw [map_left v.1 y] at t
      obtain rfl := (Addr.tip.inj (r.unique t)).1
      refine ⟨?_,Addr.tip_lt _ _ _,fun e => (Addr.permits_iff e).mp v.2.2,fun e => ⟨(Addr.permits_iff e).mp r.valid.2.2,le_rfl⟩,?_,?_⟩
      · rcases i.eq_or_lt with rfl|l
        · rcases (Nat.zero_le w).eq_or_lt with rfl|l
          · exact le_rfl
          exact (Addr.tip_right _ _ l).le
        exact (Addr.tip_left _ l _ _).le
      · intro t b
        rcases i.eq_or_lt with rfl|l
        · exact Nat.le_of_not_gt fun z => b.not_ge ((Nat.succ_le_of_lt z).eq_or_lt.elim
            (fun h => le_of_eq (congrArg (Addr.tip _ _) h)) (fun w => (Addr.tip_right _ _ w).le))
        exact ((Addr.tip_left _ l _ _).not_ge b.le).elim
      · intro e; rw [Addr.q_tip] at e;rw [e];rfl
    have z : T ≠ .sky := by rintro rfl;exact (Nat.not_lt_zero _ y)
    have b := v.2.1
    rw [Addr.size_eq z] at b y
    have ij : q ≤ T.q := by omega
    have jk : T.q < k := b
    have cap : T < (P.tip q 0).map (μ) := by
      have f := r.valid.2.1
      have h : T < P := by
        rcases lt_trichotomy T P with h|h|h
        · exact h
        · rw [← h,Addr.size_eq z] at f;omega
        have a := r.cap
        rw [Addr.map_tip,map_left r.valid.1 f] at a
        exact ((Addr.lt_tip r.valid.1 (f.trans i) h w).not_ge
          (a.trans (Addr.tip_lt _ _ _).le)).elim
      rw [Addr.map_tip,push_at,map_left r.valid.1 f]
      exact Addr.lt_tip v.1 (v.2.1.trans j.le) h 0
    have r' : Round (μ) T (P.tip q 0) := ⟨r.valid,cap.le,
      fun f e => (r.least f e).trans (Addr.tip_lt _ _ _),fun _ => ⟨by simp,rfl⟩⟩
    have a := ih v.1 ij (jk.trans j) r'
    have w' := (Addr.permits_iff z).mp v.2.2
    have t : q < k := ij.trans_lt jk
    have z' := a.lower.lt_of_ne (fun e => by rw [← e] at w';exact Nat.not_lt_zero _ w')
    refine ⟨(Addr.lt_tip r.valid t z' w).le,(Addr.tip_lt _ _ _).trans a.upper,
      fun e => w'.trans (a.degree e),fun e => ⟨Nat.zero_lt_of_lt w',(a.degree e).le⟩,?_,fun e => (t.ne' e).elim⟩
    intro n h
    rcases lt_trichotomy T (P.tip q (n+1)) with b|b|b
    · exact w'.le.trans (a.band _ b)
    · rw [b] at w';exact Nat.le_of_lt_succ w'
    by_contra! h'
    have ok : P.permits (n+1) := by
      rcases eq_or_ne P .sky with e|e
      · rw [e];exact trivial
      exact (Addr.permits_iff e).mpr ((Nat.succ_le_of_lt h').trans_lt (w'.trans (a.degree e)))
    have r : (P.tip q (n+1)).Valid := ⟨r.valid.1,r.valid.2.1,ok⟩
    exact (Addr.lt_tip r t b w).not_ge h.le

theorem GroupAt.bounds (v : GroupAt A B x q d a b P G) : Bounds q P G := by
  have h := v.cap
  rw [v.low] at h
  exact FeeStar.bounds (Table.valid v.gap) v.start (Table.lt v.gap) h

theorem GroupAt.direct (v : GroupAt A B x q d a b P G) (p : Direct B q (q+d)) :
    G = P.tip q G.deg := v.bounds.single (le_antisymm (p.2 ⟨_,v.gap⟩) v.start)

theorem GroupAt.lone (v : GroupAt A B x q d a b P G)
    (p : ∀ ⦃g i⦄, q ≤ i → B g i (q+d) → g ≤ P.tip q 0) :
    a.1 = P.tip q 0 := by
  have e := le_antisymm (p v.start v.gap) v.bounds.lower
  rcases v.kind with f|f
  · exact f.trans e
  have h := f.2.1
  rw [e] at h
  exact (Nat.not_lt_zero _ h).elim

end R5Z.Failure.FeeStar
