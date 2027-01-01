import R5ZFeeForestWeak
/-! 有名树的实记录只使用次行父及更早的名、底挂点和自身的区间。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {u v m f q d r n i j x y k w z : ℕ} {g h : Addr} {a : Item} {b : Side}

structure Stem (A : Table) (u i j k : ℕ) : Prop where
  block : RootRange A (records A i) i j
  base : 2 ≤ k
  before : k < u
  direct : Direct A u i
  groundBit : A ground u i
  pair : ∃ h T, records A i = entry u ground :: entry k h :: T

theorem from_mark (p : Mark u (records A i) (some n)) :
    2 ≤ n/2 ∧ ∃ h T, records A i = entry u ground :: entry (n/2) h :: T := by
  generalize e : records A i = S at p
  cases p with
  | @named k h T l _ =>
    rw [show (2*k+parity h T)/2 = k by unfold parity;split <;> omega]
    exact ⟨l,_,_,rfl⟩

theorem Marked.stem (z : Marked A m u v) (r : Direct A u i) (p : RootRange A (records A i) i j)
    (l : j ≤ v) (t : absName A m v i = some n) : Stem A u i j (n/2) := by
  have b := p.nonempty.trans_le l
  have e := z.shape r b
  rw [t] at e
  obtain ⟨f,h,T,w⟩ := from_mark e
  refine ⟨p,f,?_,r,(z.direct b r).bit,h,T,w⟩
  obtain ⟨_,e,c⟩ := z.first b r
  rw [w] at e
  rw [← (List.cons.inj e).2] at c
  exact lt_trans (c _ List.mem_cons_self).1 z.before

def LocalName (u i k x : ℕ) := x ≤ k ∨ x = u ∨ i ≤ x

namespace Stem
variable (p : Stem A u i j k)
include p

theorem shadow (l : i ≤ x) (e : x < j) (t : A h r x) (k0 : k < r) (f : r < i) : A h r i := by
  rcases l.eq_or_lt with rfl|l
  · exact t
  have z := (p.block.span _).mpr ⟨l,e⟩
  obtain ⟨g,z⟩ := z
  have y := Table.lower z (Table.dest p.groundBit) (ground_le (Table.valid z))
  by_contra no
  obtain ⟨w,H,u0,_,s,d⟩ := Table.order z f t no
  apply d
  by_cases b : H ≤ ground
  · exact (Table.branch y (Table.lt s) b).mpr s
  obtain ⟨h,T,r0⟩ := p.pair
  have n := (second_target r0 s (lt_of_not_ge b)).1
  exact (k0.not_ge (u0.le.trans n)).elim

theorem lower_gap (l : i ≤ x) (e : x < j) (t : A h r x) (k0 : k < r) (f : r < i) : h = ground := by
  obtain ⟨_,_,r0⟩ := p.pair
  exact le_antisymm (le_of_not_gt fun w => k0.not_ge (second_target r0 (p.shadow l e t k0 f) w).1)
    (ground_le (Table.valid t))

theorem local_id (l : i ≤ x) (e : x < j) (b : a ∈ records A x) : LocalName u i k (ofLex a).1 := by
  by_cases f : (ofLex a).1 ≤ k
  · exact .inl f
  by_cases w : i ≤ (ofLex a).1
  · exact .inr (.inr w)
  have s := (has a).mp b
  have t := p.shadow l e s.bit (lt_of_not_ge f) (lt_of_not_ge w)
  refine .inr (.inl (le_antisymm (p.direct.2 ⟨_,t⟩) (le_of_not_gt fun h => ?_)))
  have z : A ground u x := by
    rcases l.eq_or_lt with rfl|l
    · exact p.groundBit
    obtain ⟨_,m⟩ := (p.block.span _).mpr ⟨l,e⟩
    exact Table.trans p.groundBit m (ground_le (Table.valid m))
  exact (s.later h z).ne' (p.lower_gap (by assumption) e s.bit (lt_of_not_ge f) (lt_of_not_ge w))

theorem addr_eq {σ τ : ℕ → ℕ} (c : ∀ r, LocalName u i k r → σ r = τ r)
    (l : i ≤ x) (e : x < j) (t : A h r x) : h.map σ = h.map τ := by
  replace l : x ≤ k ∨ i ≤ x := .inr l
  induction h generalizing x r with
  | sky => rfl
  | tip H y n ih =>
    have t0 : A (H.tip y n) y x := Table.root t
    have v : y ≤ k ∨ i ≤ y := by
      by_contra! b
      have w := l.resolve_left (fun z => b.1.not_ge ((Table.lt t0).le.trans z))
      have y0 := p.lower_gap w e t0 b.1 b.2
      have t : y = 0 := (Addr.tip.inj y0).2.1
      omega
    have high : H.map σ = H.map τ := by
      rcases (Table.loc t).prefix with rfl|a
      · rfl
      exact ih ((Table.lt t0).trans e) a v
    rw [Addr.map_tip,Addr.map_tip,high,c y (v.imp_right Or.inr)]
end Stem
end
end R5Z.Fee.Pieces.Forest
