import R5SeriesFigureArchTotal

/-! 指标后继封闭。两类实际母项均可由原窗口数据直接生成。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}

theorem append_two (d : Shape K true q) (f : Zero.Clean q.1) : Shape K true (bump q) := by
  rw [← Zero.plus_unit K];exact .plus d (.base (.one _)) (Zero.fits_unit d.short f)

theorem Shape.bump (d : Shape K true q) : Shape K true (Gate.bump q) := by
  generalize e : true = δ at d
  induction d with
  | good => contradiction
  | base d => exact .base d.bump
  | plus a b f _ ih =>
    rw [← Zero.plus_bump _ _ (Zero.lower b.short).1.le]
    exact .plus a (ih rfl) (f.more a.short b.short)
  | @power δ j p q a d l _ =>
    subst δ
    exact append_two (.power a d l) (Zero.raised_clean a d.short.1 l)
  | @high δ j r p q a g d l h _ =>
    subst δ
    have m := marked a g d.short l
    have v := Arch.high m h
    exact append_two (.high a g d l h) (Zero.fixed_clean (v.short m) v.matched)
  | @point δ j r p q z ls v d f n _ _ =>
    subst δ;exact append_two (.point v d f n) (Zero.fixed_clean (v.short _) (v.floor _).matched.1)
  | @lower δ j r n p q z c ls v d f b u _ _ _ =>
    subst δ
    exact append_two (.lower v d f b u) (Fall.raise_clean (v.floor _) (v.cap_four _) b.short.1 u)

theorem Shape.limit_at (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2) :
    Shape K δ (limit j r p q) := by
  unfold limit;split
  · exact .port a g d.bump (under_bump a g d.short.1 l)
  exact .high a g d l ‹_›

theorem Shape.single (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (h : Shape K true c) (u : c.2 < (boundAt j r p q).2) : Shape K δ (roof (pack j r p q) c) := by
  have v : Seat K j r p q [c] (roof (pack j r p q) c) := ⟨a,g,d.short,l,.more u (.stay _ _),by simpa using h.short⟩
  rw [← row_zero (roof _ _)];exact .point v d (by simpa using h) 0

theorem run_walk (d0 : Short K q) (l : q.2 < b.2) (s : Data) (n : ℕ) :
    Walk s b (List.replicate n q) (iterate s q n) := by
  induction n generalizing s b with
  | zero => exact .stay _ _
  | succ n ih =>
    rw [List.replicate_succ,← shift]
    exact .more l (ih ((to_bump d0 d0).mpr le_rfl) _)

theorem run_seat (a : Roof K j r p) (g : 0 < r) (d : Short K q) (l : q.2 < p.2)
    (f : Short K c) (u : c.2 < (boundAt j r p q).2) (n : ℕ) :
    Seat K j r p q (List.replicate n c) (iterate (pack j r p q) c n) :=
  ⟨a,g,d,l,run_walk f u _ n,fun _ e => (List.mem_replicate.mp e).2.symm ▸ f⟩

theorem Shape.iter (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (f : Shape K true c) (u : c.2 < (boundAt j r p q).2) (n : ℕ) :
    Shape K δ (iterate (pack j r p q) c n) := by
  rw [← row_zero (iterate _ _ _)]
  exact .point (run_seat a g d.short l f.short u n) d (fun _ e => (List.mem_replicate.mp e).2.symm ▸ f) 0

end R5Series.Figure.Gate.Arch
