import R5WChartStage

/-! Isolation and the threshold at which a physical slot is consumed. -/
set_option autoImplicit false
namespace R5WChart
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WRegister R5WDescent R5WModelReview OneY.PairPTO.ACA
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n : ℕ}
  {P : Source H n X} {A : Raw (Tests V)}

theorem paired {u e : Event P} (r : row P u = row P e) (k : key P u = key P e)
    (a : side P u = false) (b : side P e = true) : Adjacent u e := by
  constructor
  · exact (lt_iff P _ _).mpr (.inr ⟨r,.inr ⟨k,by rw [a,b]; decide⟩⟩)
  intro t l
  apply le_of_not_gt
  intro m
  rw [lt_iff] at l m
  rw [r,k,a] at m
  rw [b] at l
  rcases l with l|⟨lr,l⟩ <;> rcases m with m|⟨mr,m⟩
  · exact l.not_ge m.le
  · exact l.ne mr.symm
  · exact m.ne lr.symm
  rcases l with l|⟨lk,l⟩ <;> rcases m with m|⟨mk,m⟩
  · exact l.not_ge m.le
  · exact l.ne mk.symm
  · exact m.ne lk.symm
  cases h : side P t <;> simp [h] at l m

theorem paid_pair (P : Source H n X) (x : X) : Adjacent (paid P x false) (paid P x true) :=
  paired rfl rfl rfl rfl

theorem empty_pair (P : Source H n X) (k) (h : Longer H k) :
    Adjacent (empty P k h false) (empty P k h true) := paired rfl rfl rfl rfl

/-- Physical heads are consumed at the original cut or at a genuine right cut. -/
def Gate (P : Source H n X) (e : Event P) :=
  e = first P ∨ (∃ k h, e = empty P k h true) ∨ ∃ x, e = paid P x true

theorem Gate.hit {e t : Event P} (g : Gate P e) (ne : Nonempty (Set.Iio t))
    (many : ∀ u, u < t → ∃ v, u < v ∧ v < t) (le : e ≤ t) : e < t := by
  refine le.lt_of_ne ?_
  rintro rfl
  have no {u} (a : Adjacent u e) : False := by
    obtain ⟨v,l,r⟩ := many u a.1
    exact l.not_ge (a.2 _ r)
  rcases g with rfl|⟨k,h,rfl⟩|⟨x,rfl⟩
  · obtain ⟨u⟩ := ne
    exact u.property.not_ge (bottom P _)
  · exact no (empty_pair P k h)
  exact no (paid_pair P x)

theorem below_empty {k h} {u : Event P} (l : u < empty P k h false) :
    u = first P ∨ ∃ j hj b, u = empty P j hj b ∧ HeadClock.cast H j < HeadClock.cast H k := by
  rcases cases_event P u with rfl|⟨j,hj,b,rfl⟩|rfl|⟨x,b,rfl⟩|rfl
  · exact .inl rfl
  · exact .inr ⟨_,_,b,rfl,((empty_lt P _ _ _ _ _ _).mp l).resolve_right
      fun f => (show ¬ b < false by cases b <;> decide) f.2⟩
  all_goals exact (l.not_ge (by_row P (by simp [row,empty,middle,paid,last,single,site])).le).elim

theorem isolated_empty (P : Source H n X) (a : letI := numOrder H; KeyDecode.Numbers A)
    (k) (h : Longer H k) : ∃ u, Adjacent u (empty P k h false) := by
  letI := numOrder H
  rcases a.pred k with rfl|⟨j,rfl⟩
  · exact (a.zero _ ((a.agree _ _).mpr h)).elim
  have pred (i) : HeadClock.cast H i < HeadClock.cast H (A.S j) ↔ i ≤ j := a.lt_succ _ _
  by_cases m : Longer H j
  · refine ⟨empty P j m true,(empty_lt P _ _ _ _ _ _).mpr (.inl ((pred j).mpr le_rfl)),?_⟩
    intro t l
    rcases below_empty l with rfl|⟨i,hi,b,rfl,w⟩
    · exact bottom _ _
    apply le_of_not_gt
    intro s
    rcases (empty_lt P _ _ _ _ _ _).mp s with r|⟨_,r⟩
    · exact ((pred i).mp w).not_gt r
    cases b <;> contradiction
  refine ⟨first P,by_row P (by simp [row,first,single,empty,site]),?_⟩
  intro t l
  rcases below_empty l with rfl|⟨i,hi,b,rfl,w⟩
  · exact le_rfl
  exact (m (hi.trans_le ((cast_strict H).monotone ((pred i).mp w)))).elim

theorem limit_cases (a : letI := numOrder H; KeyDecode.Numbers A) (t : Event P)
    (ne : Nonempty (Set.Iio t)) (many : ∀ u, u < t → ∃ v, u < v ∧ v < t) :
    t = middle P ∨ (∃ x, t = paid P x false) ∨ t = last P := by
  have no (g : Gate P t) := (g.hit ne many le_rfl).false
  rcases cases_event P t with rfl|⟨k,h,b,rfl⟩|rfl|⟨x,b,rfl⟩|rfl
  · exact (no (.inl rfl)).elim
  · cases b
    · obtain ⟨u,l,m⟩ := isolated_empty P a k h
      obtain ⟨v,p,q⟩ := many u l
      exact (p.not_ge (m v q)).elim
    exact (no (.inr (.inl ⟨k,h,rfl⟩))).elim
  · exact .inl rfl
  · cases b
    · exact .inr (.inl ⟨x,rfl⟩)
    exact (no (.inr (.inr ⟨x,rfl⟩))).elim
  exact .inr (.inr rfl)

theorem Gate.step {u e : Event P} (g : Gate P e) (q : Adjacent u e) :
    (∃ k h, u = empty P k h false ∧ e = empty P k h true) ∨
    (∃ x, u = paid P x false ∧ e = paid P x true) := by
  have eq {t} (a : Adjacent t e) : u = t := le_antisymm (a.2 _ q.1) (q.2 _ a.1)
  rcases g with rfl|⟨k,h,rfl⟩|⟨x,rfl⟩
  · exact (q.1.not_ge (bottom P _)).elim
  · exact .inl ⟨k,h,eq (empty_pair P k h),rfl⟩
  exact .inr ⟨x,eq (paid_pair P x),rfl⟩
end
end R5WChart
