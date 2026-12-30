import R5SeriesFigureArchRange

/-! 双模式语法由实际闭段路径、末端有限次 ε 后继和可选的幂式构成。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}
open Fall (Valid Outer inject)
open R5Series.Figure.Gate.Zero (Form Fits)

inductive Shape (K : ℕ) : Bool → Data → Prop
  | base {q : Data} (d : Form K q) : Shape K true q
  | good {p : Data} (g : Good K p) : Shape K false p
  | plus {p q : Data} (a : Shape K true p) (b : Shape K true q) (f : Fits p q) : Shape K true (Zero.add p q)
  | power {δ : Bool} {j : ℕ} {p q : Data} (a : Roof K j 0 p) (d : Shape K true q) (l : q.2 < p.2) :
      Shape K δ (inject δ j p q)
  | high {δ : Bool} {j r : ℕ} {p q : Data} (u : Roof K j r p) (g : 0 < r) (d : Shape K true q)
      (l : q.2 < p.2) (h : ¬ Near j r p) : Shape K δ (peak (pack j r p q))
  | point {δ : Bool} {j r : ℕ} {p q z : Data} {ls : List Data} (v : Seat K j r p q ls z)
      (d : Shape K true q) (f : ∀ c ∈ ls, Shape K true c) (n : ℕ) : Shape K δ (row z n)
  | lower {δ : Bool} {j r n : ℕ} {p q z c : Data} {ls : List Data} (v : Seat K j r p q ls z)
      (d : Shape K true q) (f : ∀ t ∈ ls, Shape K true t) (b : Shape K true c) (u : c.2 < (four (row z n)).2) :
      Shape K δ (project δ (row z n) c)

theorem high_read (m : Mark K j r p s) (h : ¬Near j r p) : Read j p s (peak s) :=
  (known m (.inl (high m h).matched.rank) (((Cycle.inside m 0).2).trans (crest_lt _).2).le le_rfl).1

theorem Seat.read (v : Seat K j r p q ls z) (n : ℕ) : Read j p (pack j r p q) (row z n) :=
  (known v.mark (.inr (v.short n).1) (v.le _) (v.lt _).le).1

theorem Seat.read_more (v : Seat K j r p q ls z) (δ : Bool) (d : Short K c) (l : c.2 < (four (row z n)).2) :
    Read j p (pack j r p q) (project δ (row z n) c) := by
  obtain ⟨e,x,y⟩ := v.bounds δ d.1 l;exact v.position e x.le y

theorem Shape.valid (h : Shape K δ s) : Valid K δ s := by
  induction h with
  | base d => exact d.short
  | good g => exact show Outer K _ from ⟨g.rank,Zero.matched_atom (level g),g.tier⟩
  | plus _ _ f i k => exact Zero.sum i k f
  | power a _ l i => exact Fall.inject_valid a _ i l
  | @high δ j r p q a g _ l k d =>
    have m := marked a g d l
    cases δ
    · have v := (Arch.high m k).matched
      have t := (high_read m k).tier;rw [a.good.tier.1] at t
      exact show Outer K _ from ⟨v.rank,Zero.matched_atom v,t⟩
    exact (Arch.high m k).short m
  | @point δ j r p q z ls v _ _ n _ _ =>
    cases δ
    · have b := (v.floor n).matched.1
      have t := (v.read n).tier;rw [v.roof.good.tier.1] at t
      exact show Outer K _ from ⟨b.rank,Zero.matched_atom b,t⟩
    exact v.short n
  | @lower δ j r n p q z c ls v _ _ _ u _ _ f =>
    have d : Short K c := f
    cases δ
    · obtain ⟨e,b,_⟩ := Fall.point (v.floor n) (v.cap_four n) d.1 u
      have t := (v.read_more false d u).tier;rw [v.roof.good.tier.1] at t
      exact show Outer K _ from ⟨e,b,t⟩
    obtain ⟨e,_,k⟩ := Fall.raised (v.floor n) d.1 u
    exact show Short K (project true (row z n) c) from ⟨e,k.trans (v.cap_four n)⟩

theorem Shape.short (h : Shape K true s) : Short K s := h.valid

theorem Shape.outer (h : Shape K false s) : Outer K s := h.valid

end R5Series.Figure.Gate.Arch
