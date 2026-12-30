import R5SeriesFigureCycleRead

/-! 任一完整像后取两级 ε 迭代，保留低尾幂式与局部加法。 -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace R5Series.Figure.Gate.Cycle
open Fall (Mark Read four project inject Valid Outer marked)
open R5Series.Figure.Gate.Zero (Fits Form)
variable {K j r m n : ℕ} {p q s t : Data} {δ : Bool}

inductive Shape (K : ℕ) : Bool → Data → Prop
  | base {q : Data} (d : Form K q) : Shape K true q
  | good {p : Data} (g : Good K p) : Shape K false p
  | plus {p q : Data} (a : Shape K true p) (b : Shape K true q) (f : Fits p q) : Shape K true (Zero.add p q)
  | power {δ : Bool} {j : ℕ} {p q : Data} (a : Roof K j 0 p) (d : Shape K true q) (l : q.2 < p.2) :
      Shape K δ (inject δ j p q)
  | row {δ : Bool} {j r : ℕ} {p q : Data} (a : Roof K j r p) (g : 0 < r) (d : Shape K true q)
      (l : q.2 < p.2) (n m : ℕ) : Shape K δ (point (pack j r p q) n m)
  | high {δ : Bool} {j r : ℕ} {p q : Data} (a : Roof K j r p) (g : 0 < r) (d : Shape K true q)
      (l : q.2 < p.2) (w : ¬ Tight j r (pack j r p q)) : Shape K δ (crest (pack j r p q))
  | lower {δ : Bool} {j r n m : ℕ} {p q t : Data} (a : Roof K j r p) (g : 0 < r) (d : Shape K true q)
      (l : q.2 < p.2) (b : Shape K true t) (u : t.2 < (four (point (pack j r p q) n m)).2) :
      Shape K δ (project δ (point (pack j r p q) n m) t)

theorem Shape.port (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2) :
    Shape K δ (pack j r p q) := by rw [← Wave.row_zero (pack j r p q)];exact .row a g d l 0 0

theorem row_valid (b : Mark K j r p s) (δ : Bool) (n m : ℕ) : Valid K δ (point s n m) := by
  cases δ
  · have m0 := (floor b n m).matched.1
    have z := (point_position b n m).tier;rw [b.roof.good.tier.1] at z
    exact show Outer K _ from ⟨m0.rank,Zero.matched_atom m0,z⟩
  exact point_short b n m

theorem high_valid (b : Mark K j r p s) (δ : Bool) (h : ¬ Tight j r s) : Valid K δ (crest s) := by
  cases δ
  · have m := (delayed b h).upper
    have z := (crest_known b h).tier;rw [b.roof.good.tier.1] at z
    exact show Outer K _ from ⟨m.rank,Zero.matched_atom m,z⟩
  exact crest_short b h

theorem project_valid (b : Mark K j r p s) (δ : Bool) (d : Short K q) (l : q.2 < (four (point s n m)).2) :
    Valid K δ (project δ (point s n m) q) := by
  cases δ
  · obtain ⟨e,m,_⟩ := Fall.point (floor b n m) (cap b n m) d.1 l
    have z := (locate false b d.1 l).tier;rw [b.roof.good.tier.1] at z
    exact show Outer K _ from ⟨e,m,z⟩
  obtain ⟨e,_,k⟩ := Fall.raised (floor b n m) d.1 l
  exact show Short K _ from ⟨e,k.trans (cap b n m)⟩

theorem Shape.valid (b : Shape K δ s) : Valid K δ s := by
  induction b with
  | base d => exact d.short
  | good g => exact show Outer _ _ from ⟨g.rank,Zero.matched_atom (level g),g.tier⟩
  | plus _ _ f i k => exact Zero.sum i k f
  | power a _ l i => exact Fall.inject_valid a _ i l
  | row a g _ l n m i => exact row_valid (marked a g i l) _ n m
  | high a g _ l h i => exact high_valid (marked a g i l) _ h
  | lower a g _ l _ u i k => exact project_valid (marked a g i l) _ k u

theorem Shape.short (b : Shape K true s) : Short K s := b.valid

theorem Shape.outer (b : Shape K false s) : Outer K s := b.valid

theorem Shape.old (b : Wave.Shape K δ s) : Shape K δ s := by
  induction b with
  | base d => exact .base d
  | good g => exact .good g
  | plus _ _ f i k => exact .plus i k f
  | power a _ l i => exact .power a i l
  | row a g _ l n i => exact .row a g i l 0 n
  | @peak δ j r p q a g _ l i =>
    rw [← iterate_one (pack j r p q),← first];exact .row a g i l 1 0
  | @lower δ j r n p q t a g _ l _ u i k => exact .lower (n:=0) (m:=n) a g i l k u

end R5Series.Figure.Gate.Cycle
