import R5ZFeeActiveCriterion
/-! §10.4 相对区间的首败。优先次序和前缀许可只约束不早于基点的根。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Fee.Pieces.Forest.Relative
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
variable {A B C : Table} {q d j k a e L b : ℕ} {s : Expr}

structure FirstFrom (A : Table) (b q d j : ℕ) : Prop where
  start : b ≤ q
  over : A.Over q d j
  time : ∀ ⦃a L k⦄, b ≤ a → A.Over a L k → j+d ≤ k+L
  short : ∀ ⦃a L k⦄, b ≤ a → A.Over a L k → k+L = j+d → d ≤ L
  late : ∀ ⦃a⦄, A.Over a d j → a ≤ q

theorem choose_iff : ¬ Local A b ↔ ∃ q d j, FirstFrom A b q d j := by
  classical
  refine ⟨fun n => ?_,fun ⟨_,_,_,w⟩ h => h w.start w.over⟩
  have time : ∃ t, ∃ q d j, b ≤ q ∧ A.Over q d j ∧ j+d = t := by
    by_contra y
    exact n (fun ⦃q d j⦄ l h => y ⟨_,q,d,j,l,h,rfl⟩)
  let X := Nat.find time
  have width : ∃ d, ∃ q j, b ≤ q ∧ A.Over q d j ∧ j+d = X := by
    obtain ⟨q,d,j,h,t⟩ := Nat.find_spec time;exact ⟨d,q,j,h,t⟩
  let d := Nat.find width
  obtain ⟨q,j,l,h,t⟩ := Nat.find_spec width
  let P := fun a => A.Over a d j
  let r := Nat.findGreatest P j
  refine ⟨r,d,j,⟨l.trans (Nat.le_findGreatest (P:=P) h.start.le h),
    Nat.findGreatest_spec (P:=P) h.start.le h,?_,?_,?_⟩⟩
  · intro a L k y m
    rw [t];exact Nat.find_min' time ⟨a,L,k,y,m,rfl⟩
  · intro a L k y m g
    exact Nat.find_min' width ⟨a,k,y,m,g.trans t⟩
  intro a m;exact Nat.le_findGreatest (P:=P) m.start.le m

theorem FirstFrom.no_short (w : FirstFrom A b q d j) (y : q ≤ a) (h : A.Over a L k)
    (s : L < d) (u : k+L ≤ j+d) : False :=
  s.not_ge (w.short (w.start.trans y) h (le_antisymm u (w.time (w.start.trans y) h)))

theorem FirstFrom.pending (w : FirstFrom A b q d j) (y : b ≤ a) (h : A.Over a L k) :
    Pending q d j a L k := by
  rcases (w.time y h).eq_or_lt with u|u
  · refine .inr ⟨u,?_⟩
    rcases (w.short y h u.symm).lt_or_eq with z|rfl
    · exact .inl z
    obtain rfl := Nat.add_right_cancel u
    exact .inr ⟨rfl,w.late h⟩
  exact .inl u

theorem FirstFrom.prefix (w : FirstFrom A b q d j) (n : ℕ) :
    Local (A.take n) b ↔ n ≤ j+d := by
  constructor
  · intro h
    by_contra! l
    exact h w.start (w.over.change ((take_same _ _).restrict l))
  intro z x L i y h
  have t := h.bound_end
  rw [take_n] at t
  exact (w.time y (h.change ((take_same _ _).symm.restrict
    (Nat.le_trans t (min_le_left _ _))))).not_gt ((t.trans_le (min_le_left _ _)).trans_le z)

variable {h : Addr} {i : ℕ}

theorem FirstFrom.no_split (w : FirstFrom A b q (e+L) j) (l : q ≤ a) (u : a ≤ q+e)
    (ep : 0 < e) (lp : 0 < L) (s : A.Slide A a L (q+e+1)) : False := by
  have prop : ∀ k, q ≤ k → k < j → A.Slide A a L (k+e+1) := by
    intro k m
    induction k,m using Nat.le_induction with
    | base => exact fun _ => s
    | succ k m ih =>
      intro t
      exact (factor_step l u (by omega : q < k+1)
        (w.over.prior.restrict t) (.refl _ _) (Agree.dom (fun ⦃_ _⦄ _ => Iff.rfl))
        (by rw [Nat.succ_add];exact ih (by omega)) ep lp
        (fun h => w.no_short le_rfl h (by omega) (by omega))
        (fun h => w.no_short l h (by omega) (by omega))).1
  have t := w.over.start
  have v : A.Slide A a L (j+e) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [Nat.succ_add]; exact prop _ (by omega) (by omega)
  obtain ⟨B,h,pre,b⟩ := w.over.failed
  rw [← Nat.add_assoc] at pre b
  exact b.2 ((factor_step l u t h pre b.1 v ep lp
    (fun x => w.no_short le_rfl x (by omega) (by omega))
    (fun x => w.no_short l x (by omega) (by omega))).2.match_col (Nat.lt_succ_self _) _)

theorem FirstFrom.last (w : FirstFrom A b q d j) (o : A.Ordered) : OY.LastReturn A q (q+d) := by
  have v := w.over.width
  refine ⟨by omega,fun ⦃_ _⦄ k => w.over.prior.late w.over.start le_rfl k,?_⟩
  intro a l t u
  have h : A.Return a (a+(q+d-a)) := by
    rw [Nat.add_sub_of_le t.le]
    exact u.symm
  have p := Failure.start o h
  have e : d = a-q+(q+d-a) := by omega
  have g : FirstFrom A b q (a-q+(q+d-a)) j := e ▸ w
  apply g.no_split (a:=a) l.le (by omega) (by omega) (by omega)
  rw [Nat.add_sub_of_le l.le]; exact p

theorem FirstFrom.within (w : FirstFrom A b q d j) (o : A.Ordered) : q+d < j+d ∧ j+d ≤ q+d+d := by
  have t := w.over.start
  refine ⟨by omega,?_⟩
  by_contra! f
  have r := periodic (w.over.prior.restrict (by omega : q+d+1 ≤ j)) o (w.last o)
  obtain ⟨B,s,e,b⟩ := w.over.failed
  have g : A.Slide B (q+d) d (q+d+1) :=
    (Failure.start o r).target e.symm (fun i v => by unfold push;split <;> omega)
  have m : A.Over (q+d) d j := ⟨w.over.width,by omega,B,
    crossed w.over.prior s (by omega) g w.over.width,e,b⟩
  have z := w.late m
  have dpos := w.over.width
  omega

theorem FirstFrom.front (w : FirstFrom A b q d j) (b : A h q (q+1)) :
    A (h.map (push q d)) (q+d) (q+d+1) := by
  obtain ⟨B,s,e,v⟩ := w.over.failed
  have t := w.over.start
  have y := s.carry (by omega : q+1 < j+1) b
  rw [push_at,push_right (Nat.le_succ _)] at y
  rw [show q+d+1 = q+1+d by omega]
  rcases lt_or_eq_of_le (by omega : q+1 ≤ j) with r|r
  · exact (e (by omega : q+1+d < j+d)).mp y
  subst j
  by_contra bad
  obtain ⟨k,g,l,u,_⟩ := v.1 (by omega : q+d < q+1+d) y bad
  omega

theorem FirstFrom.next (w : FirstFrom A b q d j) (o : A.Ordered) (b : A h q (q+d)) :
    A h q (q+1) ∧ A (h.map (push q d)) (q+d) (q+d+1) := by
  suffices A h q (q+1) from ⟨this,w.front this⟩
  have g := w.over.width
  rcases lt_or_eq_of_le (by omega : q+1 ≤ q+d) with l|l
  · by_contra bad
    obtain ⟨k,g,a,c,_⟩ := o l (Nat.lt_succ_self _) b bad
    omega
  rw [l];exact b

theorem FirstFrom.branch (w : FirstFrom A b q d j) (o : A.Ordered) (b : A.BelowCol q (q+d)) :
    A.BelowCol (q+d) (j+d) := by
  have y := w.over.start
  have t := (w.within o).2
  have inside : ∀ i, q < i → i ≤ j → A.BelowCol q i :=
    fun _ l u => OY.interval o (.inr b) l (by omega)
  obtain ⟨h,r⟩ := inside j y le_rfl
  obtain ⟨B,s,e,v⟩ := w.over.failed
  have c := s.carry (Nat.lt_succ_self _) r
  rw [push_at,push_right y.le] at c
  by_cases a : A (h.map (push q d)) (q+d) (j+d)
  · exact ⟨_,a⟩
  obtain ⟨k,g,l,u,m,_⟩ := v.1 (by omega : q+d < j+d) c a
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ k)
  obtain ⟨p,k⟩ := inside i (by omega) (by omega)
  have w := s.carry (by omega : i < j+1) k
  rw [push_at,push_right (by omega : q ≤ i)] at w
  exact BelowCol.trans ⟨_,(e u).mp w⟩ ⟨_,m⟩

theorem FirstFrom.all_inside (w : FirstFrom A b q d j) (o : A.Ordered) (b : A h q (q+d))
    (l : q+d < i) (t : i ≤ j+d) : A.BelowCol (q+d) i :=
  OY.interval o (.inr (w.branch o ⟨h,b⟩)) l t

end R5Z.Fee.Pieces.Forest.Relative
