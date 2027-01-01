import ScalePositions
/-! §10.4–10.6 原生返回优先次序及短周期分解。在同一有限地址表上工作。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Z.Failure
open OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {A B : Table} {q j d k a e L : ℕ}

/-- `j` 是源列，真正失配列为 `j+d`，着落于 `q+d`。 -/
structure First (A : Table) (q d j : ℕ) : Prop where
  over : A.Over q d j
  time : ∀ ⦃a L k⦄, A.Over a L k → j+d ≤ k+L
  short : ∀ ⦃a L k⦄, A.Over a L k → k+L = j+d → d ≤ L
  late : ∀ ⦃a⦄, A.Over a d j → a ≤ q

theorem choose (b : ∃ q d j, A.Over q d j) : ∃ q d j, First A q d j := by
  classical
  have time : ∃ t, ∃ q d j, A.Over q d j ∧ j+d = t := by
    obtain ⟨q,d,j,h⟩ := b;exact ⟨_,q,d,j,h,rfl⟩
  let X := Nat.find time
  have width : ∃ d, ∃ q j, A.Over q d j ∧ j+d = X := by
    obtain ⟨q,d,j,h⟩ := Nat.find_spec time;exact ⟨d,q,j,h⟩
  let d := Nat.find width
  obtain ⟨q,j,h,t⟩ := Nat.find_spec width
  let P := fun a => A.Over a d j
  let r := Nat.findGreatest P j
  refine ⟨r,d,j,Nat.findGreatest_spec (P:=P) h.start.le h,?_,?_,?_⟩
  · intro a L k m
    rw [t]; exact Nat.find_min' time ⟨a,L,k,m,rfl⟩
  · intro a L k m g
    exact Nat.find_min' width ⟨a,k,m,g.trans t⟩
  intro a m;exact Nat.le_findGreatest (P:=P) m.start.le m

theorem First.no_short (w : First A q d j) (h : A.Over a L k) (s : L < d)
    (u : k+L ≤ j+d) : False := s.not_ge (w.short h (le_antisymm u (w.time h)))

/-- 复合预报不小于实列的反面在这里写成实列不小于预报。
    两个较短周期都不失败时，只能三者全相等，并能再向前滑一格。 -/
theorem factor_step (l : q ≤ a) (u : a ≤ q+e) (t : q < k)
    (h : A.Slide B q (e+L) (k+1)) (pre : Same B A (k+e+L))
    (b : Dom (col B (k+e+L)) (col A (k+e+L)) (k+e+L))
    (p : A.Slide A a L (k+e)) (ep : 0 < e) (lp : 0 < L)
    (n₁ : ¬ A.Over q e k) (n₂ : ¬ A.Over a L (k+e)) :
    A.Slide A a L (k+e+1) ∧ Same B A (k+e+L+1) := by
  have ak : a < k+e := by omega
  have s : Span A B (push a L ∘ push q e) (k+1) := by rw [shift_pair l u];exact h
  have r : Span A A (push a L ∘ push q e) k := by
    apply (s.restrict (Nat.le_succ _)).target pre
    intro i hi
    exact (s.strict hi).trans_eq (by simp [push_right t.le,push_right ak.le])
  have z : A.Slide A q e k := p.cancel_right r (fun _ w =>
    ((pushMono q e) w).trans_eq (push_right t.le))
  obtain ⟨C,f⟩ := move_last z t
  have cb : Span C B (push a L) (push q e k) := by
    rw [push_right t.le]
    apply (p.source f.pre).target pre.symm
    exact fun _ y => ((pushMono a L) y).trans_eq (push_right ak.le)
  have v := f.slide.cancel_point s cb (Single.push t e)
    (by rw [push_right t.le]; exact Single.push ak L)
  rw [push_right t.le] at v
  obtain ⟨D,g⟩ := move_last p ak
  rcases f.pre.tri with y|y|y
  · exact (n₁ ⟨ep,t,C,f.slide,f.pre,y⟩).elim
  · have m := f.pre.column y
    have goal := v.source m.symm
    have eq : Same B A (k+e+L+1) := by
      apply pre.column
      by_contra bad
      exact n₂ ⟨lp,ak,B,goal,pre,b,bad⟩
    exact ⟨goal.target eq (fun i h => by unfold push;split <;> omega),eq⟩
  have bad := Slide.strict_lt g.slide v ak (g.pre.trans pre.symm) y
  exact (n₂ ⟨lp,ak,D,g.slide,g.pre,bad.trans_dom b⟩).elim

/-- 在最初的失败处，有更短内返回从 `a` 起仍与实表相等至 `q+e+L` 将导致矛盾。
    这里第 2 段可以从 `q+e` 处起，即含有更晚同截面根的情况。 -/
theorem First.no_split (w : First A q (e+L) j) (l : q ≤ a) (u : a ≤ q+e)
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
        (fun h => w.no_short h (by omega) (by omega))
        (fun h => w.no_short h (by omega) (by omega))).1
  have t := w.over.start
  have v : A.Slide A a L (j+e) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [Nat.succ_add]; exact prop _ (by omega) (by omega)
  obtain ⟨B,h,pre,b⟩ := w.over.failed
  rw [← Nat.add_assoc] at pre b
  exact b.2 ((factor_step l u t h pre b.1 v ep lp
    (fun x => w.no_short x (by omega) (by omega))
    (fun x => w.no_short x (by omega) (by omega))).2.match_col (Nat.lt_succ_self _) _)

end R5Z.Failure
