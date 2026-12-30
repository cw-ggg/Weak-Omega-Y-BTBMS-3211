import R5SeriesFigureArchRun

/-! 原程序在第二级上确界至下一 ζ 数之间的双拒，及新程序的严格新增族。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}
open R5Translator (cycles)

theorem refused (b : Mark K j r p s) (e : EqualRank t.1 t.2) (l : (Cycle.crest s).2 < t.2)
    (u : t.2 ≤ (peak s).2) : Refused cycles t := by
  obtain ⟨w,_,_,_,v⟩ := sync b e ((Cycle.inside b 0).2.trans l) u
  apply Gate.refused _ e
  intro d
  have a := (Cycle.success_iff _).mpr ((Cycle.graph _ _).mp d)
  have k := ((Cycle.positive_exact w e b.pos).mp a).2
  rw [v] at k
  rcases k with rfl|⟨n,m,_,_,_,_,rfl|⟨z,h,k⟩⟩
  · exact lt_irrefl _ l
  · exact l.not_ge ((Cycle.higher b n m).trans (Cycle.inside b _).2).le
  have y := (Fall.point (Cycle.floor b n m) (Cycle.cap b n m) z.short.1 h).2.2.2
  exact l.not_ge ((congrArg Prod.snd k).trans_le ((y.trans (Cycle.ceiling b n m)).trans (Cycle.inside b _).2).le)

theorem added_peak (a0 : Roof K j r p) (g : 0 < r) (d0 : Shape K true q) (l : q.2 < p.2)
    (h : ¬Near j r p) : Added (peak (pack j r p q)) := by
  have e := (Shape.high (δ:=false) a0 g d0 l h).pair
  exact ⟨e,refused (marked a0 g d0.short l) e.2.2 (crest_lt _).2 le_rfl⟩

theorem crest_seat (a0 : Roof K j r p) (g : 0 < r) (d0 : Short K q) (l : q.2 < p.2)
    (h : ¬Cycle.Tight j r (pack j r p q)) :
    Seat K j r p q [bump (unit K)] (Cycle.crest (pack j r p q)) := by
  rw [crest_eq a0 g d0 l h]
  exact ⟨a0,g,d0,l,.more (second a0 g d0 l h) (.stay _ _),by simp [(short_unit _).bump]⟩

theorem crest_mem (K : ℕ) : ∀ c ∈ [bump (unit K)], Shape K true c := by
  simpa using (show Shape K true (bump (unit K)) from .base (Zero.Form.one _).bump)

theorem strict_row (v : Seat K j r p q ls z) (n : ℕ) : z.2 < (row z (n+1)).2 := by
  have k : (row z 0).2 < (row z (n+1)).2 := v.jump.order (Nat.succ_pos _)
  rw [row_zero] at k;exact k

theorem added_rows (a0 : Roof K j r p) (g : 0 < r) (d0 : Shape K true q) (l : q.2 < p.2)
    (h : ¬Cycle.Tight j r (pack j r p q)) (n : ℕ) : Added (row (Cycle.crest (pack j r p q)) (n+1)) := by
  have v := crest_seat a0 g d0.short l h
  have e := (Shape.point (δ:=false) v d0 (crest_mem _) (n+1)).pair
  exact ⟨e,refused v.mark e.2.2 (strict_row v n) (v.lt _).le⟩

theorem added_whole (a0 : Roof K j r p) (g : 0 < r) (d0 : Shape K true q) (l : q.2 < p.2)
    (h : ¬Cycle.Tight j r (pack j r p q)) (n : ℕ) (k : Shape K true c)
    (u : c.2 < (four (row (Cycle.crest (pack j r p q)) n)).2) :
    Added (Fall.whole (row (Cycle.crest (pack j r p q)) n) c) := by
  have v := crest_seat a0 g d0.short l h
  have e := (Shape.lower (δ:=false) v d0 (crest_mem _) k u).pair
  obtain ⟨_,_,x,y⟩ := Fall.point (v.floor n) (v.cap_four n) k.short.1 u
  have w := v.at_project false k.short.1 u
  have i0 : (row (Cycle.crest (pack j r p q)) 0).2 ≤ (row (Cycle.crest (pack j r p q)) n).2 :=
    v.jump.order.monotone (Nat.zero_le _)
  rw [row_zero] at i0;exact ⟨e,refused v.mark e.2.2 (i0.trans_lt x) w.after.2.le⟩

end R5Series.Figure.Gate.Arch
