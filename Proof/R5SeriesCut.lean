import ScaleRank

/-! 从第 d 列开始计秩。根在第 d 列之前时只可删尾。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table Ordinal
open scoped Ordinal
noncomputable section

inductive Edge (d : ℕ) : Table → Table → Prop
  | take {A : Table} {x : ℕ} (w : A.n = x+1) (l : d ≤ x) : Edge d (A.take x) A
  | copy {A B : Table} {x h a n} (w : A.n = x+1) (p : Peak A x h a) (l : d ≤ a)
      (t : Tiles p.down B a x n) (wide : border x a n ≤ B.n) : Edge d (B.take (border x a n)) A

variable {A B C : Table} {d e x a n m i j k : ℕ} {h g : Addr}

theorem Edge.goes (u : Edge d B A) : Goes B A := by
  cases u with
  | take w => exact goes_take w
  | copy w p _ t l => exact .copy w p t l

theorem wf (d : ℕ) : WellFounded (Edge d) := Subrelation.wf (fun u => Edge.goes u) Table.wellFounded

scoped instance localWF (d : ℕ) : IsWellFounded Table (Edge d) := ⟨wf d⟩
def wt (d : ℕ) : Table → Ordinal.{0} := IsWellFounded.rank (Edge d)

theorem lt_wt (u : Edge d B A) : wt d B < wt d A := IsWellFounded.rank_lt_of_rel u

theorem wt_le {b : Ordinal.{0}} (t : ∀ B, Edge d B A → wt d B < b) : wt d A ≤ b := by
  apply not_lt.mp
  rw [wt, IsWellFounded.rank_eq, Ordinal.lt_iSup_iff]
  rintro ⟨⟨B,p⟩,l⟩
  exact (t B p).not_ge (Order.lt_succ_iff.mp l)

theorem wt_bound (d : ℕ) (A : Table) : wt d A ≤ A.rho := by
  induction A using (wf d).induction with
  | h A ih => exact wt_le fun B u => (ih _ u).trans_lt (Table.step_lt u.goes)

theorem wt_all (A : Table) : wt 0 A = A.rho := by
  refine le_antisymm (wt_bound _ _) ?_
  induction A using Table.wellFounded.induction with
  | h A ih =>
    apply le_of_children
    intro B v
    refine (ih _ v).trans_lt (lt_wt ?_)
    cases v with
    | pop w => exact .take w (Nat.zero_le _)
    | copy w p t l => exact .copy w p (Nat.zero_le _) t l

theorem wt_empty (u : A.n ≤ d) : wt d A = 0 := by
  refine le_antisymm (wt_le ?_) zero_le
  intro B v
  cases v with
  | take w l => omega
  | copy w p l => have := p.left; omega

theorem wt_take (u : d ≤ m) (v : m < A.n) : wt d (A.take m) < wt d A := by
  generalize e : A.n = n at v
  induction n generalizing A with
  | zero => omega
  | succ n ih =>
    have t := lt_wt (Edge.take e (by omega : d ≤ n))
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ v) with rfl|l
    · exact t
    have p := ih (A:=A.take n) (by simp [e]) l
    rw [take_take _ l.le] at p
    exact p.trans t

theorem wt_pos (l : d < A.n) : 0 < wt d A := zero_le.trans_lt (wt_take le_rfl l)

theorem wt_blank (w : A.n = x+1) (l : d ≤ x)
    (b : ∀ {g i}, d ≤ i → ¬ A g i x) : wt d A = Order.succ (wt d (A.take x)) := by
  refine le_antisymm (wt_le ?_) (Order.succ_le_iff.mpr (lt_wt (.take w l)))
  intro B u
  cases u with
  | take z _ => rw [Nat.succ.inj (z.symm.trans w)]; exact Order.lt_succ _
  | copy z p v => exact (b v ((Nat.succ.inj (z.symm.trans w)) ▸ p.bit)).elim

def output (p : Peak A x h a) (n : ℕ) := (p.build n).choose

theorem tiles (p : Peak A x h a) (n : ℕ) : Tiles p.down (output p n) a x n :=
  (p.build n).choose_spec.1

theorem size_out (p : Peak A x h a) (n : ℕ) : (output p n).n = border x a n + 1 :=
  (p.build n).choose_spec.2

def term (p : Peak A x h a) (n : ℕ) := (output p n).take (border x a n)

@[simp] theorem term_n (p : Peak A x h a) (n : ℕ) : (term p n).n = border x a n := by
  simp [term,size_out]

theorem term_step (p : Peak A x h a) (w : A.n = x+1) (l : d ≤ a) (n : ℕ) : Edge d (term p n) A :=
  .copy w p l (tiles p n) (by rw [size_out]; omega)

theorem term_eq (p : Peak A x h a) (t : Tiles p.down B a x n) (l : border x a n ≤ B.n) :
    B.take (border x a n) = term p n :=
  take_eq (((t.agree (tiles p n) p.left).restrict (Nat.le_succ _)).trans
      (take_same _ _).symm) l (term_n p n)

theorem term_pre (p : Peak A x h a) (n : ℕ) : Same (term p n) A x :=
  (((take_same _ _).restrict (border_ge _ _ n)).trans ((tiles p n).start.restrict
    (Nat.le_succ _))).trans p.down_same

theorem term_zero (p : Peak A x h a) : term p 0 = A.take x := by
  symm
  exact take_eq (term_pre p 0).symm p.bound.le (by simp [border])

theorem term_head (p : Peak A x h a) (n : ℕ) : (term p (n+1)).take (border x a n) = term p n := by
  rw [term, take_take _ (border_mono _ _ (Nat.le_succ n))]
  exact term_eq p ((tiles p _).lower n (Nat.le_succ _))
    (by rw [size_out]; exact (border_strict p.left (Nat.lt_succ_self n)).le.trans (Nat.le_succ _))

theorem term_inc (p : Peak A x h a) (l : d ≤ a) (n : ℕ) : wt d (term p n) < wt d (term p (n+1)) := by
  conv => lhs; rw [← term_head p n]
  exact wt_take ((l.trans p.left.le).trans (border_ge _ _ _)) (by rw [term_n]; exact border_strict p.left (Nat.lt_succ_self n))

theorem wt_limit (p : Peak A x h a) (w : A.n = x+1) (l : d ≤ a) :
    wt d A = ⨆ n, wt d (term p n) := by
  refine le_antisymm (wt_le ?_) (Ordinal.iSup_le fun n => (lt_wt (term_step p w l n)).le)
  have t (n : ℕ) : wt d (term p n) < ⨆ m, wt d (term p m) :=
    (term_inc p l n).trans_le (Ordinal.le_iSup _ _)
  intro B u
  cases u with
  | take z => rw [Nat.succ.inj (z.symm.trans w), ← term_zero p]; exact t 0
  | copy z q _ b v =>
    obtain rfl := Nat.succ.inj (z.symm.trans w)
    obtain ⟨rfl,rfl⟩ := p.unique q
    rw [term_eq p b v]; exact t _

end
end R5Series
