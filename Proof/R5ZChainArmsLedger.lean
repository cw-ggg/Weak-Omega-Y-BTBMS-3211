import R5ZChainArmsRates

/-! 每一个直接父价的不等式都给出实路径，无须为非直接祖先另付同价。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open WeakE.Cover (Letter slide)
variable {T : Table} {h g u : Addr} {a x n i j t k : ℕ}
variable {p s : Rates} {δ : List Letter} {q : T.Peak x h a}

theorem bills_step (r : RatesStep q n p s δ) (o : Rated T p) (l : 4 ≤ a) :
    Below (bills (term q n) s) (Next (bills T p) (x-2) (a-2) n δ) := by
  rintro w _ _ ⟨g,t,y,m,b,rfl,rfl,c⟩
  cases origins q b with
  | @old k i j u d e v =>
    have z := unmoved l m
    have t := Table.lt v.bit
    have f := r.old d z e v b
    rw [adjust l z,adjust l (z.trans t.le)]
    exact .cheaper (.lift d (by omega) (o z v).2 (lower_bill z v)) (c.trans f)
  | @lower k i u d e v f =>
    have z := l.trans e.le
    obtain ⟨u',v'⟩ := r.lower d e v f b
    rw [adjust_end l q.left,adjust l z]
    exact .cheaper (.seam d (o z v).1 (o z v).2 u' (lower_bill z v)) (c.trans v')
  | @root k u d v f =>
    obtain ⟨b',ne,m',l',f'⟩ := r.root d v f b
    rw [adjust_end l q.left,adjust l l]
    have y : bills T p b' (x-2) (a-2) :=
      ⟨_,_,_,l,peak_edge q,rfl,rfl,l'.trans r.budget.under.le⟩
    exact .cheaper (.seam d ne m' l' y) (c.trans f')

def RatesTrim (T : Table) (x : ℕ) (p s : Rates) :=
  ∀ ⦃u i j⦄, 4 ≤ i → j < x → RecordEdge T u i j → s u i j ≤ p u i j

theorem bills_trim (r : RatesTrim T x p s) : Below (bills (T.take x) s) (Trim (bills T p) (x-2)) := by
  rintro w _ _ ⟨g,i,j,m,b,rfl,rfl,c⟩
  have v := (take_bit.mp b.bit).1
  have a := b.same (take_same _ _).symm v
  have := Table.lt b.bit
  exact ⟨by omega,g,i,j,m,a,rfl,rfl,c.trans (r m v a)⟩

structure Book (F : Table → Rates → Prop) : Prop where
  active : ∀ ⦃T p⦄, F T p → Rated T p
  trim : ∀ ⦃T p x⦄, F T p → T.n = x+1 → 4 ≤ x → ∃ s, RatesTrim T x p s ∧ F (T.take x) s
  step : ∀ ⦃T p x g a⦄, F T p → T.n = x+1 → ∀ q : T.Peak x g a, 4 ≤ a →
    ∀ n, ∃ s δ, RatesStep q (n+1) p s δ ∧ F (term q (n+1)) s
end R5ZChainArms
