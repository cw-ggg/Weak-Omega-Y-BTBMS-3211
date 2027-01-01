import R5ZFeeLinkBack
/-! §10.5 对照真实主点后的前两列。第一低孩子、第一次副列及其首后裔的旧号支撑。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
open Failure
variable {A B : Table} {H h g t F : Addr} {r m q j d x i : ℕ}

/-- t 是最低行，F 是本次自由组的第一次。只在存在第一低孩子的相应行处查副列。 -/
structure Quiet (A : Table) (q r : ℕ) (t F : Addr) : Prop where
  bottom : ∀ ⦃h⦄, A h (r+1) (r+2) → h ≤ t
  ended : A t (r+1) (r+2) → A F r (r+2) → ∀ ⦃i h⦄, A h i (r+2) → h ≤ F
  silent : A t (r+1) (r+2) → A F r (r+2) → A t (r+2) (r+3) →
    ∀ ⦃i h⦄, q ≤ i → A h i (r+3) → h ≤ t

/-- 目标最后一列在各格的上限是一枚已实付的行。故预报还在这行以上有付款时，不能只靠旧格补偿。 -/
theorem under_agree (w : Forecast A B q d j) (k : x ≤ j) (a : A F i (x+d)) (b : B F i (x+d))
    (c : ∀ ⦃v h⦄, A h v (x+d) → h ≤ F)
    (l : ∀ ⦃v h⦄, i < v → A h v (x+d) → B h v (x+d)) :
    Agree (col B (x+d)) (col A (x+d)) (x+d) ∧ x < j := by
  have down : ∀ ⦃v h⦄, A h v (x+d) → B h v (x+d) := by
    intro v h y
    have o := w.pre.restrict (Nat.add_le_add_right k d)
    rcases lt_trichotomy v i with t|rfl|t
    · exact (Table.branch b t (c y)).mpr ((o (Table.lt a)).mpr ((Table.branch a t (c y)).mp y))
    · exact Table.lower b ((o.loc (Table.lt y)).mpr (Table.loc y)) (c y)
    exact l t y
  have e : Agree (col B (x+d)) (col A (x+d)) (x+d) :=
    Dom.antisymm (w.through k) (fun ⦃_ _⦄ _ y n => (n (down y)).elim)
  exact ⟨e,k.lt_of_ne fun c => w.strict.2 (c ▸ e)⟩

local notation "μ" => push q d

theorem first_two (w : Forecast A B q d j) (l : q ≤ r) (k : r+1 < j)
    (v : Quiet A (q+d) (r+d) (t.map (μ)) (F.map (μ)))
    (b : A t (r+1) (r+2)) (a : A F r (r+2)) :
    r+2 < j ∧ A (t.map (μ)) (r+d+1) (r+d+2) ∧ A (F.map (μ)) (r+d) (r+d+2) ∧
      ∀ ⦃i h⦄, A h i (r+2) → h ≤ F := by
  have u := l.trans (Nat.le_succ r)
  have z : r+2 ≤ j := k
  have n := w.next k u b
  have h := w.matchAll.carry (Nat.lt_succ_of_le z) b
  have c := w.matchAll.carry (Nat.lt_succ_of_le z) a
  rw [push_right u,push_right (by omega : q ≤ r+2),Nat.add_right_comm r 1 d] at h
  rw [push_right l,push_right (by omega : q ≤ r+2)] at c
  have y : A (t.map (μ)) (r+d+1) (r+d+2) := by
    rwa [Nat.add_right_comm r d 1,Nat.add_right_comm r d 2]
  have late : ∀ ⦃i g⦄, r+d < i → A g i (r+2+d) → B g i (r+2+d) := by
    intro i g z' e
    have o := Table.lt e
    have q' : i = r+d+1 := by omega
    subst i
    have cap := v.bottom (h:=g) (by rwa [Nat.add_right_comm r d 2])
    exact Table.lower h ((w.pre.loc (o.trans_le (Nat.add_le_add_right z d))).mpr (Table.loc e)) cap
  have hit : A (F.map (μ)) (r+d) (r+2+d) := by
    by_contra bad
    obtain ⟨_,_,s,_,p,d⟩ := w.through z (Table.lt c) c bad
    exact d (late s p)
  have top := v.ended y (by rwa [Nat.add_right_comm r d 2])
  have cap : ∀ ⦃i h⦄, A h i (r+2+d) → h ≤ F.map (μ) := by
    intro i h t
    exact top (i:=i) (by rwa [Nat.add_right_comm r d 2])
  obtain ⟨eq,s⟩ := under_agree w z hit c cap late
  refine ⟨s,y,by rwa [Nat.add_right_comm r d 2],?_⟩
  intro i h e
  have f := w.matchAll.carry (Nat.lt_succ_of_le z) e
  rw [push_right (by omega : q ≤ r+2)] at f
  exact (Addr.strict w.matchAll.strict).le_iff_le.mp (cap ((eq (Table.lt f)).mp f))

theorem third (w : Forecast A B q d j) (l : q ≤ r) (k : r+2 < j)
    (d0 : A t (r+2) (r+3)) (u : ∀ ⦃i h⦄, q+d ≤ i → A h i (r+d+3) → h ≤ t.map (μ))
    (v : q ≤ i) (b : A h i (r+3)) : h ≤ t := by
  have y := w.next k (show q ≤ r+2 by omega) d0
  have e := w.matchAll.carry (Nat.succ_le_succ k) d0
  rw [push_right (by omega : q ≤ r+2),push_right (by omega : q ≤ r+3)] at e
  have a := w.matchAll.carry (Nat.succ_le_succ k) b
  rw [push_right v,push_right (by omega : q ≤ r+3)] at a
  rw [Nat.add_right_comm r d 3] at u
  by_contra! f
  have n : ¬ A (h.map (μ)) (i+d) (r+3+d) := fun t =>
    (Addr.strict w.matchAll.strict f).not_ge (u (Nat.add_le_add_right v d) t)
  obtain ⟨i',g,s,t,m,z⟩ := w.through k (Table.lt a) a n
  have low := u ((Nat.add_le_add_right v d).trans s.le) m
  have old : r+2+d < j+d := by omega
  apply z
  rcases (show i' ≤ r+2+d by omega).eq_or_lt with rfl|r
  · exact Table.lower e ((w.pre.loc old).mpr (Table.loc m)) low
  exact (Table.branch e r low).mpr ((w.pre old).mpr ((Table.branch y r low).mp m))

theorem Quiet.pull (w : Forecast A B q d j) (l : q ≤ r) (k : r+1 < j)
    (v : Quiet A (q+d) (r+d) (t.map (μ)) (F.map (μ))) : Quiet A q r t F := by
  constructor
  · intro h e
    have u := w.next k (l.trans (Nat.le_succ _)) e
    rw [Nat.add_right_comm r 1 d,Nat.add_right_comm r 2 d] at u
    exact (Addr.strict w.matchAll.strict).le_iff_le.mp (v.bottom u)
  · intro b a;exact (first_two w l k v b a).2.2.2
  intro b a f i h s e
  obtain ⟨p,y,z,_⟩ := first_two w l k v b a
  have m := w.next p (by omega : q ≤ r+2) f
  rw [Nat.add_right_comm r 2 d,Nat.add_right_comm r 3 d] at m
  exact third w l p f (v.silent y z m) s e

/-- 第一次高位可能正是组顶。 -/
def initial (H : Addr) (r : ℕ) := if H.deg = 1 then H else H.tip r 1

theorem initial_shift (p : Entry A q d j r m H) : (initial H r).map (μ) = initial H (r+d) := by
  have e := early_map (d:=d) p.left.paid.1 p.old
  rw [initial,initial];split
  · exact e
  rw [Addr.map_tip,e,push_right p.fromQ]

/-- 公用两个号的最底地址在移号前后相同。 -/
abbrev ground : Addr := .tip .sky 0 0

theorem ground_fixed (p : Entry A q d j r m H) : ground.map (μ) = ground := by
  have y := p.old
  rw [ground,Addr.map_tip,push_left (by omega : 0 < q)];rfl
end R5Z.Fee
