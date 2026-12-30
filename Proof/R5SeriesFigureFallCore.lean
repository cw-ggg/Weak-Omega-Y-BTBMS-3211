import R5SeriesFigureFallDissect

/-! 原余类中的正父号跌落处，只保留下一个 ε 点以上的部分。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Series.Figure.Gate.Fall
open BTBMS (Forest)
open R5Series.Figure.Gate.Zero (Located)
variable {K j r n : ℕ} {p q s t : Data}

def CoreY (K : ℕ) (s : List ℕ) := Zero.CoreY K s ∧
  (s < [1,K+4,2,K+6,4] ∨ s.take (spanY s) ++ [4] < s)

def CoreB (K : ℕ) (x : Forest) := Zero.CoreB K x ∧
  (x < (Nest.Power.row K 0).2 ∨ (four ([],Project.cutB x (spanB x))).2 < x)

instance (K : ℕ) (s : List ℕ) : Decidable (CoreY K s) := by unfold CoreY;infer_instance
instance (K : ℕ) (x : Forest) : Decidable (CoreB K x) := by unfold CoreB;infer_instance

theorem above (a : Short K s) (c : Zero.CoreY K s.1) (l : ¬s.1 < [1,K+4,2,K+6,4]) :
    ∃ j r p, Located K j r s p ∧ 0 < r ∧ Mark K j r p (slice s) ∧ (slice s).2 < s.2 := by
  have m := (Zero.below_j a).not.mp l
  obtain ⟨k,h⟩ := c.2.resolve_left l
  rcases Zero.locate a (le_of_not_gt m) with g|⟨j,r,p,w⟩
  · rw [(all_indices g).1,(all_stops g).1] at k;exact (lt_irrefl _ k).elim
  obtain ⟨i,_,b,_⟩ := w.sync a.1
  rw [i,b,offset] at k
  have g : 0 < r := by split at k <;> omega
  obtain ⟨u,t,_⟩ := lower_slice a w g h
  exact ⟨_,_,_,w,g,u,t⟩

theorem test (a : Short K s) : CoreY K s.1 ↔ CoreB K s.2 := by
  have h := Gate.start K;rw [Nest.Power.zero_row] at h
  rw [CoreY,CoreB,← Zero.test a]
  apply and_congr_right;intro c
  rw [h]
  by_cases l : s.1 < [1,K+4,2,K+6,4]
  · exact iff_of_true (.inl l) (.inl ((Zero.below_j a).mp l))
  rw [or_iff_right l,or_iff_right ((Zero.below_j a).not.mp l)]
  obtain ⟨_,_,_,_,_,m,_⟩ := above a c l
  exact m.short.2.1.lt a.1

theorem old (a : Mark K j r p s) (e : Short K t) (c : Zero.Clean t.1) (l : s.2 < t.2)
    (u : t.2 ≤ (four s).2) : Zero.CoreY K t.1 ∧ ¬ CoreY K t.1 := by
  obtain ⟨w,b,o,_,h⟩ := a.local_sync e.1 l u
  obtain ⟨i,_,z,_⟩ := w.sync e.1
  have q : ¬t.1 < [1,K+4,2,K+6,4] := by
    rw [Zero.below_j e]
    have f := a.limit.matched.1.header
    apply not_lt_of_ge
    apply le_trans _ l.le
    have g := (short_good (good_seed K 0)).1
    apply le_of_not_gt
    intro d
    rw [← Gate.start] at d
    have y := (a.short.1.1.lt g).mpr d
    rw [Gate.front] at y
    exact y.not_ge (f.symm.trans_le (pre_le _ _))
  refine ⟨⟨c,.inr ⟨by rw [i,z,offset,if_pos a.pos];omega,(o.trans_lt b.word).ne⟩⟩,?_⟩
  intro d
  have k : (four (slice t)).1 < t.1 := d.2.resolve_left q
  rw [h] at k
  exact u.not_gt ((a.short.2.1.lt e.1).mp k)

theorem strict (a : Mark K j r p s) :
    Zero.CoreY K (four s).1 ∧ ¬ CoreY K (four s).1 ∧ Zero.CoreB K (four s).2 ∧ ¬ CoreB K (four s).2 := by
  have b := a.short.2
  obtain ⟨c,d⟩ := old a b (Zero.fixed_clean b a.limit.matched.2) (four_lt a) le_rfl
  exact ⟨c,d,(Zero.test b).mp c,(test b).not.mp d⟩

theorem reduce (a : Short K s) (c : Zero.CoreY K s.1) (h : ¬ CoreY K s.1) :
    ∃ j r p, Roof K j r p ∧ 0 < r ∧ Short K (body s) ∧ (body s).2 < p.2 ∧
      slice s = pack j r p (body s) ∧ (body s).1.length < s.1.length ∧ width (body s) < width s ∧
      (s = four (slice s) ∨ ∃ q, Short K q ∧ q.2 < (four (slice s)).2 ∧ s = raise (slice s) q ∧
        q.1.length < s.1.length ∧ width q < width s) := by
  have m := not_and.mp h c
  obtain ⟨j,r,p,w,g,k,l⟩ := above a c (not_or.mp m).1
  obtain ⟨d,f,y,b,u⟩ := index a.1 w g
  refine ⟨_,_,_,k.roof,g,d,f,y,b,u,?_⟩
  have v : s.2 ≤ (four (slice s)).2 := le_of_not_gt fun r => (not_or.mp m).2 ((k.short.2.1.lt a.1).mpr r)
  rcases v.eq_or_lt with e|e
  · exact .inl (Prod.ext ((a.1.equal k.short.2.1).mpr e) e)
  obtain ⟨q,o,t,z⟩ := (raised_iff k.limit k.short.2.2 l e a.1).mpr c.1
  obtain ⟨_,_,r,b⟩ := project_sizes true k o t
  have g1 : q.1.length < (raise (slice s) q).1.length := r rfl
  have g2 : width q < width (raise (slice s) q) := b
  rw [← z] at g1 g2
  exact .inr ⟨_,⟨o,t.trans k.short.2.2⟩,t,z,g1,g2⟩

end R5Series.Figure.Gate.Fall
