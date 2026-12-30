import R5SeriesFigureCycleExact

/-! 新余类只留下低于 J 的主项，或严格高于双列迭代字面界的首次跌落主项。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Cycle
open BTBMS (Forest)
open Fall (four Mark)
open Wave (peak)
variable {K j r n m : ℕ} {p q s t : Data}

def CoreY (K : ℕ) (s : List ℕ) := Zero.CoreY K s ∧
  (s < [1,K+4,2,K+6,4] ∨ s.take (spanY s) ++ [4,5,5] < s)

def CoreB (K : ℕ) (x : Forest) := Zero.CoreB K x ∧
  (x < (Nest.Power.row K 0).2 ∨ (crest ([],Project.cutB x (spanB x))).2 < x)

instance (K : ℕ) (s : List ℕ) : Decidable (CoreY K s) := by unfold CoreY;infer_instance
instance (K : ℕ) (x : Forest) : Decidable (CoreB K x) := by unfold CoreB;infer_instance

theorem test (a : Short K s) : CoreY K s.1 ↔ CoreB K s.2 := by
  have h := Gate.start K;rw [Nest.Power.zero_row] at h
  rw [CoreY,CoreB,← Zero.test a]
  apply and_congr_right;intro c
  rw [h]
  by_cases l : s.1 < [1,K+4,2,K+6,4]
  · exact iff_of_true (.inl l) (.inl ((Zero.below_j a).mp l))
  rw [or_iff_right l,or_iff_right ((Zero.below_j a).not.mp l)]
  obtain ⟨_,_,_,_,_,b,_⟩ := Fall.above a c l
  have w := (compare b (.inr a.1)).not
  rw [not_le,not_le,crest_word] at w;exact w

theorem subset (c : CoreY K s.1) : Wave.CoreY K s.1 := by
  obtain ⟨g,l|l⟩ := c
  · exact ⟨⟨g,.inl l⟩,.inl l⟩
  have u : (peak (slice s)).1 < (crest (slice s)).1 := by
    rw [crest,top];exact (List.lt_iff_lex_lt _ _).mpr (by simpa only [List.append_nil] using
      (List.Lex.append_left (fun a b : ℕ => a < b) (t₁:=[]) (t₂:=[5]) .nil (peak (slice s)).1))
  have m : (four (slice s)).1 < (peak (slice s)).1 := by
    rw [four,peak];exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (.cons .nil) _)
  rw [crest_word] at u
  exact ⟨⟨g,.inr (m.trans (u.trans l))⟩,.inr (u.trans l)⟩

theorem subsetB (a : Short K s) (c : CoreB K s.2) : Wave.CoreB K s.2 :=
  (Wave.test a).mp (subset (s:=s) ((test a).mpr c))

theorem old (a : Mark K j r p s) (e : Short K t) (c : Zero.Clean t.1) (l : (peak s).2 < t.2)
    (u : t.2 ≤ (crest s).2) : Wave.CoreY K t.1 ∧ ¬CoreY K t.1 := by
  obtain ⟨w,b,o,_,h⟩ := local_sync a e.1 ((Wave.bottom_peak a).trans l) u
  obtain ⟨i,_,z,_⟩ := w.sync e.1
  have y : ¬(peak s).1 < [1,K+4,2,K+6,4] := by
    have m := Wave.strict a;exact fun g => m.2.1 ⟨m.1,.inl g⟩
  have q := ((Wave.short a).1.lt e.1).mpr l
  have k : (peak (slice t)).1 < t.1 := by rw [h];exact q
  have m : (four (slice t)).1 < t.1 := by
    rw [h];exact (a.short.2.1.lt e.1).mpr ((Wave.higher a).trans l)
  refine ⟨⟨⟨⟨c,.inr ⟨by rw [i,z,Gate.offset,if_pos a.pos];omega,(o.trans_lt b.word).ne⟩⟩,.inr m⟩,.inr k⟩,?_⟩
  intro d
  have g : (crest (slice t)).1 < t.1 := by rw [crest_word];exact d.2.resolve_left (fun g => y (q.trans g))
  rw [h] at g;exact g.not_ge ((compare a (.inr e.1)).mpr u)

theorem strict (a : Mark K j r p s) : let x := iterate s 2
    Wave.CoreY K x.1 ∧ ¬CoreY K x.1 ∧ Wave.CoreB K x.2 ∧ ¬CoreB K x.2 := by
  have b := below a 2
  obtain ⟨c,d⟩ := old a b (Zero.fixed_clean b (blocks a 2).matched.1)
    (order a (by decide : 1 < 2)) (inside a _).2.le
  exact ⟨c,d,(Wave.test b).mp c,(test b).not.mp d⟩

end R5Series.Figure.Gate.Cycle
