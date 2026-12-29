import R5SeriesFigureSearch
import R5SeriesFigureBoundary

/-! 双头第二父号为零后的第一代可双向识别，两个输入方向直接由秩唯一性配合。 -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace R5Series.Figure

variable {p q : Data} {j n : ℕ}

theorem Last.rank (h : Last j p) (n : ℕ) : R5Translator.EqualRank (next p n).1 (next p n).2 := by
  obtain ⟨_,g⟩ := h.path
  exact g.good.boundary h.len h.wide h.mark n

theorem Last.zero (h : Last j p) : next p 0 = cut p j := by
  obtain ⟨_,g⟩ := h.path
  have u := (h.rank 0).identify (g.good.pre h.wide).rank
  have t : (next p 0).1 = (cut p j).1 := by
    have a := g.good.len
    rw [h.len] at a
    obtain ⟨y,x,rfl,_⟩ := h.info
    rw [raw_next]
    change (OmegaY.Expansion.Dynamics.next y.val 0).val = y.val.val.take (j+2)
    change y.val.val.length = _ at a
    rw [OmegaY.Expansion.Dynamics.next_zero,a,show j+1+2-1=j+2 by omega]
  exact Prod.ext t (u.mp t)

namespace Edge

theorem Output.rank (b : Output p) : R5Translator.EqualRank p.1 p.2 := by
  obtain ⟨_,_,_,h,rfl⟩ := b;exact h.rank _

theorem pair (h : Output p) : toOrdinary p.1 = some p.2 ∧ toWeak p.2 = some p.1 := by
  have a := h.rank
  obtain ⟨_,p,n,f,rfl⟩ := h
  constructor
  · obtain ⟨q,e⟩ := matchY f n
    obtain ⟨b,t⟩ := sound (validY _) e
    have l := (b.rank.identify a).mp (of_decide_eq_true t)
    rw [toOrdinary,e,Option.map_some,l]
  obtain ⟨q,e⟩ := matchB f n
  obtain ⟨b,t⟩ := sound (validB _) e
  have l := (b.rank.identify a).mpr (of_decide_eq_true t)
  rw [toWeak,e,Option.map_some,l]

theorem graph (s : List ℕ) (x : BTBMS.Forest) : toOrdinary s = some x ↔ Output (s,x) := by
  constructor
  · intro a
    obtain ⟨p,e,rfl⟩ := Option.map_eq_some_iff.mp a
    obtain ⟨h,t⟩ := sound (validY _) e
    rw [← of_decide_eq_true t];exact h
  exact fun h => (pair h).1

theorem inverse (s : List ℕ) (x : BTBMS.Forest) : toOrdinary s = some x ↔ toWeak x = some s := by
  rw [graph]
  refine ⟨fun h => (pair h).2,?_⟩
  intro a
  obtain ⟨p,e,rfl⟩ := Option.map_eq_some_iff.mp a
  obtain ⟨h,t⟩ := sound (validB _) e
  rw [← of_decide_eq_true t];exact h

end Edge
end R5Series.Figure

def R5Translator.figureEdge : R5Translator.Translation where
  toOrdinary := R5Series.Figure.Edge.toOrdinary
  toWeak := R5Series.Figure.Edge.toWeak
  inverse := R5Series.Figure.Edge.inverse
  sound h := ((R5Series.Figure.Edge.graph _ _).mp h).rank

def R5Translator.figuresPlus : R5Translator.Translation :=
  R5Translator.figures.merge R5Translator.figureEdge
