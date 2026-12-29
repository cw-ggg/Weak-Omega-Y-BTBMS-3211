import R5HighLevelsLex
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
namespace R5HighLevels
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5HighAux.Old R5HighBody R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
local infixr:67 " ::: " => Hist.cons
variable {X S : Ty} {v : Layout X} {i j : Fn X N} {a b : Fn X A} {x y : Fn X U}
open R5WFreeze R5WKeys R5WChanges R5WInternal R5WPool Classical

theorem readGet (h : Calc v i) (l : Calc v j) :
    Calc v (fun m t => get m.R (i m t) (j m t)) :=
  Calc.apply (show Raw.PR R5WInternal.readCell from compute_pr _ _) (h.pair l)

theorem glyphs (p : At v x) (q : At v y) (h : Calc v i) (l : Calc v j) :
    Cmp (L:=fun m => Glyph m.B.H) v (fun m t => glyph m.R m.B.H (x m t) (i m t))
      (fun m t => glyph m.R m.B.H (y m t) (j m t)) := by
  have u := Calc.apply Raw.PR.id.right h
  have w := Calc.apply Raw.PR.id.right l
  have a := Cmp.numbers (Calc.apply Raw.PR.id.left h) (Calc.apply Raw.PR.id.left l)
  have b := Cmp.numbers (Calc.apply R5WHistory.diff_pr (u.pair (Calc.apply phys_pr (addr p))))
    (Calc.apply R5WHistory.diff_pr (w.pair (Calc.apply phys_pr (addr q))))
  exact (a.lex b).lex (Cmp.marks (inkRead p u) (inkRead q w))

theorem texts (p : At v x) (q : At v y) (h : Calc v i) (l : Calc v j) :
    Read v (fun m t => m.e.order.weight (x m t) (i m t) < m.e.order.weight (y m t) (j m t)) := by
  have d := Calc.var (snd v nat)
  have g := glyphs (p.fst nat) (q.fst nat) (readGet (h.fst nat) d) (readGet (l.fst nat) d)
  have s := g.pad (d.lt (Calc.apply (len_pr Raw.PR.id) (h.fst nat)))
    (d.lt (Calc.apply (len_pr Raw.PR.id) (l.fst nat)))
  exact (Cmp.first (f:=fun m t => text m.R m.B.H (x m t) (i m t))
    (g:=fun m t => text m.R m.B.H (y m t) (j m t)) s).congr fun m _ => (m.e.order.cmp ..).symm

theorem rises (p : At v x) (h : Calc v i) :
    Calc v (fun m t => rise m.R (R5WFreeze.address m.R m.B.H (x m t)) (i m t)) := by
  have e := Calc.apply (rise_pr Raw.PR.id.left Raw.PR.id.right) ((addr p).pair h)
  exact Read.congr e fun m _ => by simp only [m.R.left_pair,m.R.right_pair]

theorem sheets (p : At v x) (h : Calc v i) :
    Calc v (fun m t => sheet m.R (R5WFreeze.address m.R m.B.H (x m t)) (i m t)) := by
  have e := Calc.apply (sheet_pr Raw.PR.id.left Raw.PR.id.right) ((addr p).pair h)
  exact Read.congr e fun m _ => by simp only [m.R.left_pair,m.R.right_pair]

theorem hasEntry (p : At v x) (h : Calc v i) :
    Read v (fun m t => has m.R (R5WFreeze.address m.R m.B.H (x m t)) (i m t)) := by
  refine (addr p).bind (p:=fun m t z => has m.R z (i m t)) ?_
  refine (h.fst nat).bind (p:=fun m t z => has m.R t.2 z) ?_
  have e := test (has_pr Raw.PR.id.left Raw.PR.id.right) ((snd v nat).fst nat) (snd _ nat)
  exact e.congr fun m _ => by rw [m.R.left_pair,m.R.right_pair]

theorem bodies (p : At v x) (q : At v y) :
    Read v (fun m t => m.e.split.body (x m t) < m.e.split.body (y m t)) := by
  have d := Calc.var (snd v nat)
  have r := p.fst nat
  have s := q.fst nat
  have a := sheets r d
  have b := sheets s d
  have c := Cmp.mk (L:=fun m => m.e.A) (texts r s a b) (texts s r b a)
  have e := c.pad (hasEntry r d) (hasEntry s d)
  exact (Cmp.first (f:=fun m t => bodyRow m.R m.e.order (x m t))
    (g:=fun m t => bodyRow m.R m.e.order (y m t)) e).congr fun m _ => (m.e.complete.below ..).symm

end
end R5HighLevels
