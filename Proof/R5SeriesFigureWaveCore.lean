import R5SeriesFigureWaveRange

/-! 正父号完整代换后的主指标只需要保留 ε 迭代上确界以上的余类。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Series.Figure.Gate.Wave
open BTBMS (Forest)
open Fall (four Mark)
variable {K j r n : ℕ} {p q s t : Data}

def CoreY (K : ℕ) (s : List ℕ) := Fall.CoreY K s ∧
  (s < [1,K+4,2,K+6,4] ∨ s.take (spanY s) ++ [4,5] < s)

def CoreB (K : ℕ) (x : Forest) := Fall.CoreB K x ∧
  (x < (Nest.Power.row K 0).2 ∨ (peak ([],Project.cutB x (spanB x))).2 < x)

instance (K : ℕ) (s : List ℕ) : Decidable (CoreY K s) := by unfold CoreY;infer_instance
instance (K : ℕ) (x : Forest) : Decidable (CoreB K x) := by unfold CoreB;infer_instance

theorem test (a : Short K s) : CoreY K s.1 ↔ CoreB K s.2 := by
  have h := Gate.start K;rw [Nest.Power.zero_row] at h
  rw [CoreY,CoreB,← Fall.test a]
  apply and_congr_right;intro c
  rw [h]
  by_cases l : s.1 < [1,K+4,2,K+6,4]
  · exact iff_of_true (.inl l) (.inl ((Zero.below_j a).mp l))
  rw [or_iff_right l,or_iff_right ((Zero.below_j a).not.mp l)]
  obtain ⟨_,_,_,_,_,m,_⟩ := Fall.above a c.1 l
  exact (short m).1.lt a.1

theorem old (a : Mark K j r p s) (e : Short K t) (c : Zero.Clean t.1) (l : (four s).2 < t.2)
    (u : t.2 ≤ (peak s).2) : Fall.CoreY K t.1 ∧ ¬ CoreY K t.1 := by
  have m := (Fall.four_lt a).trans l
  obtain ⟨w,b,o,_,h⟩ := local_sync a e.1 m u
  obtain ⟨i,_,z,_⟩ := w.sync e.1
  have y : ¬(four s).1 < [1,K+4,2,K+6,4] := by
    have t := Fall.strict a
    exact fun g => t.2.1 ⟨t.1,.inl g⟩
  have q := (a.short.2.1.lt e.1).mpr l
  have k : (four (slice t)).1 < t.1 := by rw [h];exact q
  refine ⟨⟨⟨c,.inr ⟨by rw [i,z,offset,if_pos a.pos];omega,(o.trans_lt b.word).ne⟩⟩,.inr k⟩,?_⟩
  intro d
  have g : (peak (slice t)).1 < t.1 := d.2.resolve_left (fun g => y (q.trans g))
  rw [h] at g
  exact u.not_gt (((short a).1.lt e.1).mp g)

theorem strict (a : Mark K j r p s) :
    Fall.CoreY K (peak s).1 ∧ ¬ CoreY K (peak s).1 ∧ Fall.CoreB K (peak s).2 ∧ ¬ CoreB K (peak s).2 := by
  have b := short a
  obtain ⟨c,d⟩ := old a b (Zero.fixed_clean b (matched a)) (higher a) le_rfl
  exact ⟨c,d,(Fall.test b).mp c,(test b).not.mp d⟩

theorem reduce (a : Short K s) (c : Fall.CoreY K s.1) (h : ¬ CoreY K s.1) :
    ∃ j r p, Roof K j r p ∧ 0 < r ∧ Short K (body s) ∧ (body s).2 < p.2 ∧
      slice s = pack j r p (body s) ∧ (body s).1.length < s.1.length ∧ width (body s) < width s ∧
      Image K true (slice s) s ∧
      (∀ n, Short K (restore true s) → (restore true s).2 < (four (row (slice s) n)).2 →
        s = Fall.project true (row (slice s) n) (restore true s) →
        (restore true s).1.length < s.1.length ∧ width (restore true s) < width s) := by
  have m := not_and.mp h c
  obtain ⟨j,r,p,w,g,k,l⟩ := Fall.above a c.1 (not_or.mp m).1
  obtain ⟨d,f,y,b,u⟩ := Fall.index a.1 w g
  have v : s.2 ≤ (peak (slice s)).2 := le_of_not_gt fun r => (not_or.mp m).2 (((short k).1.lt a.1).mpr r)
  exact ⟨_,_,_,k.roof,g,d,f,y,b,u,(raised_iff k a.1 l.le v).mpr c.1.1,fun _ => index_sizes k⟩

end R5Series.Figure.Gate.Wave
