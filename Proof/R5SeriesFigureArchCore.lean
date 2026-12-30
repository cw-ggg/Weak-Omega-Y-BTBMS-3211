import R5SeriesFigureArchNearEnd

/-! 新的两侧余类等价且严格缩小。高于 J 的部分必来自非紧邻出口并严格超过下一 ζ 数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}
open BTBMS (Forest)
def CoreY (K : ℕ) (s : List ℕ) := Zero.CoreY K s ∧
  (s < [1,K+4,2,K+6,4] ∨ s.take (spanY s) ++ [4,6] < s)

def CoreB (K : ℕ) (x : Forest) := Zero.CoreB K x ∧
  (x < (Nest.Power.row K 0).2 ∨ (peak ([],Project.cutB x (spanB x))).2 < x)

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
  rw [not_le,not_le,peak_word] at w;exact w

theorem subset (c : CoreY K s.1) : Cycle.CoreY K s.1 := by
  obtain ⟨g,l|l⟩ := c
  · exact ⟨g,.inl l⟩
  have h := (crest_lt (slice s)).1;rw [Cycle.crest_word] at h;exact ⟨g,.inr (h.trans l)⟩

theorem subsetB (a : Short K s) (c : CoreB K s.2) : Cycle.CoreB K s.2 :=
  (Cycle.test a).mp (subset (s:=s) ((test a).mpr c))

theorem remaining (a : Short K s) (d : CoreY K s.1) (l : ¬s.1 < [1,K+4,2,K+6,4]) :
    ∃ j r p, Zero.Located K j r s p ∧ 0 < r ∧ ¬Near j r p ∧ Mark K j r p (slice s) ∧
      High K (slice s) ∧ (peak (slice s)).2 < s.2 := by
  obtain ⟨j,r,p,w,g,b,_⟩ := Fall.above a d.1 l
  have h : (peak (slice s)).2 < s.2 := lt_of_not_ge fun h => ((compare b (.inr a.1)).mpr h).not_gt (d.2.resolve_left l)
  have k : ¬Near j r p := fun i0 => (near_index w g a.1 i0).not_gt h
  exact ⟨_,_,_,w,g,k,b,high b k,h⟩

theorem old (a0 : Mark K j r p s) (e : Short K t) (c0 : Zero.Clean t.1) (l : (Cycle.crest s).2 < t.2)
    (u : t.2 ≤ (peak s).2) : Cycle.CoreY K t.1 ∧ ¬CoreY K t.1 := by
  obtain ⟨w,b,o,_,h⟩ := local_sync a0 e.1 ((Cycle.inside a0 0).2.trans l) u
  obtain ⟨i,_,z,_⟩ := w.sync e.1
  have y : ¬(Wave.peak s).1 < [1,K+4,2,K+6,4] := by
    have m := Wave.strict a0;exact fun g => m.2.1 ⟨m.1,.inl g⟩
  have q0 := ((Wave.short a0).1.lt e.1).mpr ((Cycle.inside a0 1).2.trans l)
  have k : (Cycle.crest (slice t)).1 < t.1 := by
    rw [h];exact lt_of_not_ge fun f => l.not_ge ((Cycle.compare a0 (.inr e.1)).mp f)
  rw [Cycle.crest_word] at k
  refine ⟨⟨⟨c0,.inr ⟨by rw [i,z,Gate.offset,if_pos a0.pos];omega,(o.trans_lt b.word).ne⟩⟩,.inr k⟩,?_⟩
  intro d0
  have r0 : (peak (slice t)).1 < t.1 := d0.2.resolve_left (fun g => y (q0.trans g))
  rw [h] at r0;exact r0.not_ge ((compare a0 (.inr e.1)).mpr u)

theorem strict (a0 : Roof K j r p) (g : 0 < r) (d0 : Short K q) (l : q.2 < p.2)
    (h : ¬Cycle.Tight j r (pack j r p q)) : let x := four (Cycle.crest (pack j r p q))
    Cycle.CoreY K x.1 ∧ ¬CoreY K x.1 ∧ Cycle.CoreB K x.2 ∧ ¬CoreB K x.2 := by
  have v := crest_seat a0 g d0 l h
  have b0 := v.short 1
  obtain ⟨c0,d1⟩ := old v.mark b0 (Zero.fixed_clean b0 (v.floor 1).matched.1) (strict_row v 0) (v.lt _).le
  rw [← Wave.row_one]
  exact ⟨c0,d1,(Cycle.test b0).mp c0,(test b0).not.mp d1⟩

end R5Series.Figure.Gate.Arch
