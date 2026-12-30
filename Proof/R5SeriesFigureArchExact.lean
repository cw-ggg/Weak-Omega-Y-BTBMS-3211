import R5SeriesFigureArchNew

/-! 原始单出口窗口中的程序命中判据。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}
open Fall (inject)

def Tail (K j r : ℕ) (p q t : Data) :=
  t = peak (pack j r p q) ∨ Side.Route K false (pack j r p q) (boundAt j r p q) t

theorem seat_window (m : Mark K j r p s) (e : EqualRank t.1 t.2) (l : s.2 ≤ t.2) (u : t.2 ≤ (peak s).2) :
    Window K j r t p := by
  rcases l.eq_or_lt with y|y
  · rw [← (show Real K t from .inl e).eq m.limit.matched.1 y];exact m.occ.window m.roof m.pos
  exact (window m e y u).1

theorem peak_window (m : Mark K j r p s) (h : ¬Near j r p) : Window K j r (peak s) p :=
  seat_window m (high m h).matched.rank (((Cycle.inside m 0).2).trans (crest_lt _).2).le le_rfl

theorem Seat.window (v : Seat K j r p q ls z) (n : ℕ) : Window K j r (row z n) p :=
  seat_window v.mark (v.floor n).matched.1.rank (v.le _) (v.lt _).le

theorem Seat.whole_window (v : Seat K j r p q ls z) (d0 : Index K c) (l : c.2 < (four (row z n)).2) :
    Window K j r (project false (row z n) c) p := by
  have w := v.at_project false d0 l
  exact seat_window v.mark (Fall.point (v.floor n) (v.cap_four n) d0 l).1 w.before w.after.2.le

theorem read_index (v : Read j p (pack j r p q) t) (a0 : Roof K j r p) (g : 0 < r)
    (d0 : Shape K true q) (l : q.2 < p.2) : body t = q :=
  v.body_eq.trans (unpack a0 g d0.short.1 l).2.2.2.2.1

theorem positive_exact (a0 : Window K j r t p) (e : EqualRank t.1 t.2) (h : 0 < r) :
    Success t ↔ Shape K true (body t) ∧ Tail K j r p (body t) t := by
  rw [success_iff]
  constructor
  · rintro ⟨k,b⟩
    cases b with
    | good g => exact (a0.no_good e g).elim
    | @power _ i s q f d l =>
      have u := Zero.Image.window f ⟨_,d.short.1,l,rfl⟩
      have z := (a0.compare e u).2.2.1;omega
    | @point _ i y s q z ls v d f n =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := a0.compare e (v.window n)
      rw [read_index (v.read n) v.roof v.pos d v.low]
      exact ⟨d,.inr ⟨_,_,_,v.walk,f,.inl rfl⟩⟩
    | high f g d l u =>
      have m := marked f g d.short l
      obtain ⟨rfl,rfl,rfl,rfl⟩ := a0.compare e (peak_window m u)
      rw [read_index (high_read m u) f g d l];exact ⟨d,.inl rfl⟩
    | lower v d f b u =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := a0.compare e (v.whole_window b.short.1 u)
      rw [read_index (v.read_more false b.short u) v.roof v.pos d v.low]
      exact ⟨d,.inr ⟨_,_,_,v.walk,f,.inr ⟨_,b,u,rfl⟩⟩⟩
  rintro ⟨d,f⟩
  obtain ⟨_,l,_⟩ := a0.index e h
  refine ⟨K,?_⟩
  rcases f with c|k
  · have u := possible (marked a0.roof h d.short l) (.inl e) (congrArg Prod.snd c)
    exact c.symm ▸ (Shape.high a0.roof h d l u)
  exact Side.route_shape a0.roof h d l k
theorem zero_exact (a : Window K j 0 t p) (e : EqualRank t.1 t.2) :
    Success t ↔ Zero.Image K j p t ∧ Shape K true (Zero.un j t) := by
  rw [success_iff]
  constructor
  · rintro ⟨k,b⟩
    cases b with
    | good g => exact (a.no_good e g).elim
    | @power _ i s q f d l =>
      have w : Zero.Image k i s (inject false i s q) := ⟨_,d.short.1,l,rfl⟩
      obtain ⟨rfl,rfl,_,rfl⟩ := a.compare e (w.window f)
      exact ⟨w,by rw [inject,if_neg (by decide),Zero.unpack f d.short.1 l];exact d⟩
    | point v d f n => have z := (a.compare e (v.window n)).2.2.1;have := v.pos;omega
    | high f g d l u => have z := (a.compare e (peak_window (marked f g d.short l) u)).2.2.1;omega
    | lower v d f b u => have z := (a.compare e (v.whole_window b.short.1 u)).2.2.1;have := v.pos;omega
  rintro ⟨g,d⟩
  obtain ⟨_,h,u,_⟩ := g.read a.roof
  exact ⟨K,by rw [u];exact .power a.roof d h⟩

end R5Series.Figure.Gate.Arch
