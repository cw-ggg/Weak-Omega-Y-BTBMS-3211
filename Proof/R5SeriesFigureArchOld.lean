import R5SeriesFigureArchForms

/-! 原双列迭代即单位指标的重复，原上确界为单位后继指标的完整闭段。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}

theorem unit_walk (v : Zone K s b) (n : ℕ) :
    Walk s b (List.replicate n (unit K)) (Cycle.iterate s n) := by
  induction n generalizing s b with
  | zero => exact .stay _ _
  | succ n ih =>
    have g := ih (v.enter (short_unit _) v.one)
    rw [List.replicate_succ,← Cycle.shift,← roof_unit _ K];exact .more v.one g

theorem unit_seat (a0 : Roof K j r p) (g : 0 < r) (d0 : Short K q) (l : q.2 < p.2) (n : ℕ) :
    Seat K j r p q (List.replicate n (unit K)) (Cycle.iterate (pack j r p q) n) := by
  refine ⟨a0,g,d0,l,unit_walk (initial_zone a0 g d0 l) n,?_⟩
  intro c m0;rw [(List.mem_replicate.mp m0).2];exact short_unit _

theorem unit_mem (K n : ℕ) : ∀ c ∈ List.replicate n (unit K), Shape K true c := by
  intro c m0;rw [(List.mem_replicate.mp m0).2];exact .base (.one _)

theorem second (a0 : Roof K j r p) (g : 0 < r) (d0 : Short K q) (l : q.2 < p.2)
    (h : ¬Cycle.Tight j r (pack j r p q)) : (bump (unit K)).2 < (boundAt j r p q).2 := by
  unfold boundAt;split
  · rename_i f
    have ne : unit K ≠ q := fun e => h ((Cycle.tight_iff a0 g d0 l).mpr ⟨f.1,e.symm,f.2⟩)
    have k0 : (unit K).2 < q.2 := lt_of_le_of_ne (unit_le d0)
      fun e => ne (Prod.ext (((short_unit _).1.equal d0.1).mpr e) e)
    exact (to_bump (short_unit _).bump d0).mpr (bump_le (short_unit _) d0 k0)
  have b0 := marked a0 g d0 l
  have i := (unit_le d0).trans_lt (start a0 g d0 l).1
  exact (bump_le (short_unit _) b0.short.1 i).trans_lt (((Cycle.inside b0 0).2).trans (crest_lt _).2)

theorem crest_eq (a0 : Roof K j r p) (g : 0 < r) (d0 : Short K q) (l : q.2 < p.2)
    (h : ¬Cycle.Tight j r (pack j r p q)) :
    Cycle.crest (pack j r p q) = roof (pack j r p q) (bump (unit K)) := by
  have v0 := (initial_zone a0 g d0 l).allows (short_unit _).bump (second a0 g d0 l h)
  have k := (Cycle.delayed (marked a0 g d0 l) h).upper.rank
  have e : (Cycle.crest (pack j r p q)).1 = (roof (pack j r p q) (bump (unit K))).1 := by
    rw [Cycle.crest_word,next_word _ (short_unit _),roof_unit,Wave.peak,List.append_assoc];rfl
  exact Prod.ext e ((k.identify v0.head.matched.rank).mp e)

theorem Shape.port (a0 : Roof K j r p) (g : 0 < r) (d0 : Shape K true q) (l : q.2 < p.2) :
    Shape K δ (pack j r p q) := by
  rw [← row_zero (pack j r p q)];exact .point (unit_seat a0 g d0.short l 0) d0 (unit_mem _ _) 0

theorem Shape.old (m : Cycle.Shape K δ t) : Shape K δ t := by
  induction m with
  | base d => exact .base d
  | good d => exact .good d
  | plus _ _ f u v => exact .plus u v f
  | power a _ l i => exact .power a i l
  | row a g _ l n m i => exact .point (unit_seat a g i.short l n) i (unit_mem _ _) m
  | @high δ j r p q a g _ l h i =>
    have v : Seat K j r p q [bump (unit K)] (roof (pack j r p q) (bump (unit K))) := by
      refine ⟨a,g,i.short,l,.more (second a g i.short l h) (.stay _ _),?_⟩
      simp [(short_unit K).bump]
    rw [crest_eq a g i.short l h,← row_zero (roof _ _)]
    exact .point v i (by simpa using (show Shape K true (bump (unit K)) from .base (Zero.Form.one _).bump)) 0
  | @lower δ j r n m p q t a g _ l _ u i k => exact .lower (n:=m) (unit_seat a g i.short l n) i (unit_mem _ _) k u

end R5Series.Figure.Gate.Arch
