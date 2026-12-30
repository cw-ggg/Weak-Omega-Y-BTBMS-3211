import R5SeriesFigureWaveRead

/-! 单出口后允许取任意次 ε 后继、迭代上确界，或相邻迭代之间的幂式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace R5Series.Figure.Gate.Wave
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
      (l : q.2 < p.2) (n : ℕ) : Shape K δ (Wave.row (pack j r p q) n)
  | peak {δ : Bool} {j r : ℕ} {p q : Data} (a : Roof K j r p) (g : 0 < r) (d : Shape K true q)
      (l : q.2 < p.2) : Shape K δ (Wave.peak (pack j r p q))
  | lower {δ : Bool} {j r n : ℕ} {p q t : Data} (a : Roof K j r p) (g : 0 < r) (d : Shape K true q)
      (l : q.2 < p.2) (b : Shape K true t) (u : t.2 < (four (Wave.row (pack j r p q) n)).2) :
      Shape K δ (project δ (Wave.row (pack j r p q) n) t)

theorem Shape.port (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2) :
    Shape K δ (pack j r p q) := by rw [← row_zero (pack j r p q)];exact .row a g d l _

theorem row_valid (b : Mark K j r p s) (δ : Bool) (n : ℕ) : Valid K δ (row s n) := by
  cases δ
  · have m := (floor b n).matched.1
    have z := (row_position b n).tier;rw [b.roof.good.tier.1] at z
    exact show Outer K _ from ⟨m.rank,Zero.matched_atom m,z⟩
  exact row_short b n

theorem peak_valid (b : Mark K j r p s) (δ : Bool) : Valid K δ (peak s) := by
  cases δ
  · have m := matched b
    have z := (read_peak b).tier;rw [b.roof.good.tier.1] at z
    exact show Outer K _ from ⟨m.rank,Zero.matched_atom m,z⟩
  exact short b

theorem project_valid (b : Mark K j r p s) (δ : Bool) (d : Short K q) (l : q.2 < (four (row s n)).2) :
    Valid K δ (project δ (row s n) q) := by
  cases δ
  · obtain ⟨e,m,_⟩ := Fall.point (floor b n) (cap b n) d.1 l
    have z := (locate false b d.1 l).tier;rw [b.roof.good.tier.1] at z
    exact show Outer K _ from ⟨e,m,z⟩
  obtain ⟨e,_,k⟩ := Fall.raised (floor b n) d.1 l
  exact show Short K _ from ⟨e,k.trans (cap b n)⟩

theorem Shape.valid (b : Shape K δ s) : Valid K δ s := by
  induction b with
  | base d => exact d.short
  | good g => exact show Outer _ _ from ⟨g.rank,Zero.matched_atom (level g),g.tier⟩
  | plus _ _ f i k => exact Zero.sum i k f
  | power a _ l i => exact Fall.inject_valid a _ i l
  | row a g _ l n i => exact row_valid (marked a g i l) _ n
  | peak a g _ l i => exact peak_valid (marked a g i l) _
  | lower a g _ l _ u i k => exact project_valid (marked a g i l) _ k u

theorem Shape.short (b : Shape K true s) : Short K s := b.valid

theorem Shape.outer (b : Shape K false s) : Outer K s := b.valid

theorem Shape.old (b : Fall.Shape K δ s) : Shape K δ s := by
  induction b with
  | base d => exact .base d
  | good g => exact .good g
  | plus _ _ f i k => exact .plus i k f
  | port a g _ l i => exact .port a g i l
  | power a _ l i => exact .power a i l
  | four a g _ l i => rw [← row_one];exact .row a g i l _
  | @lower δ j r p q t a g _ l _ u i k => rw [← row_zero (pack j r p q)] at u ⊢;exact .lower a g i l k u

end R5Series.Figure.Gate.Wave
