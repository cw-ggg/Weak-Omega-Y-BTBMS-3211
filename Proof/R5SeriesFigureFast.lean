import R5SeriesFigureAffine
import R5SeriesFigureEdgeRun

/-! 直接互译。两个方向都仅调用普通森林的真实展开。 -/
set_option autoImplicit false
namespace R5Series.Figure.Fast
open Affine (build build_eq)

def toOrdinary := FastEdge.toOrdinary build
def toWeak := FastEdge.toWeak build

theorem forward (s : List ℕ) : toOrdinary s = Edge.toOrdinary s :=
  FastEdge.forward (fun l n => build_eq l (n+1)) s

theorem back (x : BTBMS.Forest) : toWeak x = Edge.toWeak x :=
  FastEdge.back (fun l n => build_eq l (n+1)) x

theorem graph (s : List ℕ) (x : BTBMS.Forest) : toOrdinary s = some x ↔ Edge.Output (s,x) := by
  rw [forward,Edge.graph]

theorem inverse (s : List ℕ) (x : BTBMS.Forest) : toOrdinary s = some x ↔ toWeak x = some s := by
  rw [forward,back,Edge.inverse]

end R5Series.Figure.Fast

namespace R5Translator
open R5Series.Figure (Fast.graph)

def figureEdgeDirect : Translation where
  toOrdinary := R5Series.Figure.Fast.toOrdinary
  toWeak := R5Series.Figure.Fast.toWeak
  inverse := R5Series.Figure.Fast.inverse
  sound h := ((R5Series.Figure.Fast.graph _ _).mp h).rank

theorem figureEdgeDirect_eq : figureEdgeDirect = figureEdge := by
  unfold figureEdgeDirect figureEdge
  congr 1
  · exact funext R5Series.Figure.Fast.forward
  exact funext R5Series.Figure.Fast.back

def figuresFast : Translation := figuresDirect.merge figureEdgeDirect

theorem figuresFast_eq : figuresFast = figuresPlus := by
  rw [figuresFast,figuresDirect_eq,figureEdgeDirect_eq];rfl

end R5Translator

namespace R5Series.Figure.Fast
open R5Translator (figuresFast)

theorem full_graph (s : List ℕ) (x : BTBMS.Forest) :
    figuresFast.toOrdinary s = some x ↔ Domain (s,x) := by
  rw [R5Translator.figuresFast_eq,plus_graph]

theorem full_inverse (s : List ℕ) (x : BTBMS.Forest) :
    figuresFast.toOrdinary s = some x ↔ figuresFast.toWeak x = some s := figuresFast.inverse s x

theorem full_pair {p : Data} (h : Domain p) : figuresFast.toOrdinary p.1 = some p.2 ∧
    figuresFast.toWeak p.2 = some p.1 ∧ R5Translator.EqualRank p.1 p.2 := by
  rw [R5Translator.figuresFast_eq];exact h.pair

end R5Series.Figure.Fast
