import R5SeriesEight

/-! 用严格递增的零次地址记录公开列的实际行。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Series.Rows
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OneY.Normalization (push pull)
open Grid (H GH Roll)
noncomputable section

abbrev Row (i : ℕ) := bare i 0

theorem inc : StrictMono Row := fun _ _ h => Addr.tip_left _ h _ _

structure Lines (A : Table) (x n : ℕ) (f : ℕ → ℕ) : Prop where
  two : 2 ≤ n
  zero : f 0 = 0
  one : f 1 = 2
  sorted : ∀ {i j}, i < j → j < n → f i < f j
  active : ∀ {i}, i < n → A (Row (f i)) (f i) x
  cover : ∀ {g k}, A g k x → ∃ i, i < n ∧ g = Row (f i)

variable {A B : Table} {e r x n a i j k d m : ℕ} {h g : Addr} {f t : ℕ → ℕ}

namespace Lines

theorem same (s : Lines A x n f) (q : ∀ {h i}, A h i x ↔ B h i x) : Lines B x n f :=
  ⟨s.two,s.zero,s.one,s.sorted,fun b => q.mp (s.active b),fun b => s.cover (q.mpr b)⟩

theorem mono (s : Lines A x n f) (u : i ≤ j) (v : j < n) : f i ≤ f j := by
  rcases u.eq_or_lt with rfl|u
  · exact le_rfl
  exact (s.sorted u v).le

theorem prior (s : Lines A x n f) (l : i < n) (_w : j < n) (u : f i ≤ f j) : i ≤ j :=
  le_of_not_gt (fun v => u.not_gt (s.sorted v l))

theorem start (s : Lines A x n f) : A G 0 x ∧ A H 2 x := by
  have b := s.two
  have z := s.active (show 0 < n by omega)
  have o := s.active (show 1 < n by omega)
  rw [s.zero] at z;rw [s.one] at o;exact ⟨z,o⟩

theorem init (s : Lines A x n f) (p : A.Peak x (Row (f j)) a) (l : j < n)
    (b : Lines A a m t) : j ≤ m ∧ ∀ i, i < j → f i = t i := by
  have u := show f j ≤ a from Table.le p.bit
  have step (i : ℕ) (y : i < j) : i < m ∧ f i = t i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have v := s.sorted y l
      obtain ⟨k,w,q⟩ := b.cover ((branch p.bit (v.trans_le u) (inc v).le).mp (s.active (y.trans l)))
      have eq := inc.injective q
      have k0 : i ≤ k := le_of_not_gt fun z => (s.sorted z (y.trans l)).ne
        ((ih _ z (z.trans y)).2.trans eq.symm)
      have h := k0.trans_lt w
      refine ⟨h,le_antisymm ?_ ((b.mono k0 w).trans_eq eq.symm)⟩
      by_contra! w'
      obtain ⟨o,d,e⟩ := s.cover (Table.trans (b.active h) p.bit (inc (w'.trans v)).le)
      have e0 := inc.injective e
      have o0 : o < i := lt_of_not_ge fun z => w'.not_ge ((s.mono z d).trans_eq e0.symm)
      exact (b.sorted o0 h).ne ((ih _ o0 (o0.trans y)).2.symm.trans e0.symm)
  exact ⟨le_of_not_gt fun z => (lt_irrefl _ (step m z).1),fun i h => (step i h).2⟩

theorem lowerAt (s : Lines A x n f) (p : A.Peak x (Row (f j)) a) (u : j < n)
    (b : Lines A a m t) : Lines p.down x m t := by
  obtain ⟨l,z⟩ := s.init p u b
  refine ⟨b.two,b.zero,b.one,b.sorted,fun {i} h => (p.left_iff (lt (b.active h))).mpr (b.active h),?_⟩
  intro g i v
  rcases lt_or_ge i a with k|k
  · exact b.cover ((p.left_iff k).mp v)
  obtain ⟨o,d⟩ := (p.right_iff k).mp v
  obtain ⟨y,h,rfl⟩ := s.cover o
  have g : y < j := lt_of_not_ge fun v => d.not_ge (inc.monotone (s.mono v h))
  exact ⟨y,g.trans_le l,congrArg Row (z _ g)⟩

end Lines
end
end R5Series.Rows
