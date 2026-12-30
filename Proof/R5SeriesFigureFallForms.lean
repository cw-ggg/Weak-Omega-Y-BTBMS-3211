import R5SeriesFigureFallRead

/-! 局部和整秩滚动解析的共同语法。所有正父号窗口都允许接入一次跌落，内部可继续递归。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Series.Figure.Gate.Fall
open R5Translator (EqualRank)
open R5Series.Figure.Gate.Zero (Clean Fits Form)
open R5Global (Atom)
variable {K j r a m n : ℕ} {p q s t : Data} {δ : Bool}

def inject (δ : Bool) (j : ℕ) (p q : Data) := if δ then pack j 0 p q else Zero.whole j p q

inductive Shape (K : ℕ) : Bool → Data → Prop
  | base {q : Data} (d : Form K q) : Shape K true q
  | good {p : Data} (g : Good K p) : Shape K false p
  | plus {p q : Data} (a : Shape K true p) (b : Shape K true q) (f : Fits p q) : Shape K true (Zero.add p q)
  | port {δ : Bool} {j r : ℕ} {p q : Data} (a : Roof K j r p) (g : 0 < r) (d : Shape K true q)
      (l : q.2 < p.2) : Shape K δ (pack j r p q)
  | power {δ : Bool} {j : ℕ} {p q : Data} (a : Roof K j 0 p) (d : Shape K true q) (l : q.2 < p.2) :
      Shape K δ (inject δ j p q)
  | four {δ : Bool} {j r : ℕ} {p q : Data} (a : Roof K j r p) (g : 0 < r) (d : Shape K true q)
      (l : q.2 < p.2) : Shape K δ (Fall.four (pack j r p q))
  | lower {δ : Bool} {j r : ℕ} {p q t : Data} (a : Roof K j r p) (g : 0 < r) (d : Shape K true q)
      (l : q.2 < p.2) (b : Shape K true t) (u : t.2 < (Fall.four (pack j r p q)).2) :
      Shape K δ (project δ (pack j r p q) t)

structure Outer (K : ℕ) (p : Data) : Prop where
  rank : EqualRank p.1 p.2
  atom : Atom p.1
  tier : tierY p.1 = K ∧ tierB p.2 = K

def Valid (K : ℕ) (δ : Bool) (p : Data) := if δ then Short K p else Outer K p

theorem marked (a : Roof K j r p) (g : 0 < r) (d : Short K q) (l : q.2 < p.2) :
    Mark K j r p (pack j r p q) := ⟨a,g,_,d.1,l,rfl⟩

theorem Mark.valid (b : Mark K j r p s) (δ : Bool) : Valid K δ s := by
  cases δ
  · have m := b.limit.matched.1
    have w := b.occ.window b.roof b.pos
    exact show Outer K s from ⟨m.rank,Zero.matched_atom m,w.tier,Zero.Window_tier w m.rank⟩
  exact b.short.1

theorem Mark.top_valid (b : Mark K j r p s) (δ : Bool) : Valid K δ (four s) := by
  cases δ
  · have m := b.limit.matched.2
    exact show Outer K _ from ⟨m.rank,Zero.matched_atom m,by rw [← b.roof.good.tier.1];exact (read_four b).tier⟩
  exact b.short.2

theorem Mark.project_valid (b : Mark K j r p s) (δ : Bool) (d : Short K q) (l : q.2 < (four s).2) :
    Valid K δ (project δ s q) := by
  cases δ
  · obtain ⟨e,m,_⟩ := point b.limit b.short.2.2 d.1 l
    have z := (read_project false b d.1 l).tier
    rw [b.roof.good.tier.1] at z
    exact show Outer K (whole s q) from ⟨e,m,z⟩
  obtain ⟨e,_,k⟩ := raised b.limit d.1 l
  exact show Short K (raise s q) from ⟨e,k.trans b.short.2.2⟩

theorem inject_valid (a : Roof K j 0 p) (δ : Bool) (d : Short K q) (l : q.2 < p.2) :
    Valid K δ (inject δ j p q) := by
  cases δ
  · obtain ⟨e,m,_⟩ := Zero.point a d.1 l
    have w := Zero.Image.window a ⟨_,d.1,l,rfl⟩
    exact show Outer K _ from ⟨e,m,w.tier,Zero.Window_tier w e⟩
  obtain ⟨e,k⟩ := Zero.raised a d.1 l
  exact Zero.small a e k

theorem Shape.valid (b : Shape K δ s) : Valid K δ s := by
  induction b with
  | base d => exact d.short
  | good g => exact show Outer _ _ from ⟨g.rank,Zero.matched_atom (level g),g.tier⟩
  | plus _ _ f i k => exact Zero.sum i k f
  | port a g _ l i => exact (marked a g i l).valid _
  | power a _ l i => exact inject_valid a _ i l
  | four a g _ l i => exact (marked a g i l).top_valid _
  | lower a g _ l _ u i k => exact (marked a g i l).project_valid _ k u

theorem Shape.short (b : Shape K true s) : Short K s := b.valid

theorem Shape.outer (b : Shape K false s) : Outer K s := b.valid

theorem Shape.old (b : Zero.Top K s) : Shape K false s := by
  cases b with
  | good g => exact .good g
  | port a g d l => exact .port a g (.base d) l
  | power a d l => exact .power a (.base d) l

theorem closed (K : ℕ) : Zero.Closed K (Shape K true) := by
  refine ⟨fun g => .base (.good g),fun _ _ f a b => .plus a b f,?_⟩
  intro j r p q w _ l d
  rcases Nat.eq_zero_or_pos r with rfl|g
  · exact .power w d l
  exact .port w g d l

end R5Series.Figure.Gate.Fall
