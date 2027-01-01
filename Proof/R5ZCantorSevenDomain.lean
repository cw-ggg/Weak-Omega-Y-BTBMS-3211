import R5ZCantorSevenGraph
/-! Both cuts are by literal syntax. The ordinary end point is excluded. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Cantor.Queries.Seven
open Weak (Word)
open BTBMS (Forest)
open Roots (raw)
open R5Translator (EqualRank)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)

theorem left (s : GeneratedExpr) : Y.score (raw s) < bound ↔ raw s < endY := by
  obtain ⟨t,_,e,_⟩ := edge
  rw [bound,← e,y_score,y_score,R5Global.less]

theorem right (t : Cut) : B.score t.val.val < bound ↔ t.val.val < endB := by
  obtain ⟨_,s,_,e,_⟩ := edge
  rw [← right_edge,← e,b_score,b_score,R5TriProbe.compare]

theorem forward (x : Word) (y : Forest) :
    program.toOrdinary x = some y ↔ EqualRank x y ∧ x < endY := by
  apply (graph x y).trans
  apply and_congr_right
  rintro ⟨s,_,rfl,_⟩
  exact left s

theorem backward (y : Forest) (x : Word) :
    program.toWeak y = some x ↔ EqualRank x y ∧ y < endB := by
  apply (reverse_graph y x).trans
  apply and_congr_right
  rintro ⟨_,t,_,rfl,_⟩
  exact right t

theorem acceptsY (x : Word) : (∃ y, program.toOrdinary x = some y) ↔
    (∃ s : GeneratedExpr, raw s = x) ∧ x < endY := by
  constructor
  · rintro ⟨y,e⟩
    obtain ⟨⟨s,_,i,_⟩,l⟩ := (forward _ _).mp e
    exact ⟨⟨s,i⟩,l⟩
  rintro ⟨⟨s,rfl⟩,l⟩
  have t := (left s).mpr l
  rw [y_score] at t
  obtain ⟨y,h,_⟩ := R5ZSiteMin.letters.cut_checkY ycut bcut s ((cut_raw s).mpr t)
  exact ⟨_,h⟩

theorem acceptsB (y : Forest) : (∃ x, program.toWeak y = some x) ↔
    (∃ t : Cut, t.val.val = y) ∧ y < endB := by
  constructor
  · rintro ⟨x,e⟩
    obtain ⟨⟨_,t,_,i,_⟩,l⟩ := (backward _ _).mp e
    exact ⟨⟨t,i⟩,l⟩
  rintro ⟨⟨t,rfl⟩,l⟩
  obtain ⟨s,u,i,j,k⟩ := edge
  have h := (right t).mpr l
  rw [b_score,bound,← i,y_score,k] at h
  obtain ⟨x,p⟩ := Y.initial s _ (h.le.trans (le_of_eq k.symm))
  exact ⟨_,(backward _ _).mpr ⟨⟨x,t,rfl,rfl,p⟩,l⟩⟩

theorem ordered {x u : Word} {y v : Forest}
    (p : program.toOrdinary x = some y) (q : program.toOrdinary u = some v) : x < u ↔ y < v := by
  obtain ⟨s,t,rfl,rfl,e⟩ := program.sound p
  obtain ⟨a,b,rfl,rfl,f⟩ := program.sound q
  rw [← R5Global.less s a,← R5TriProbe.compare t b,e,f]

end R5Z.Cantor.Queries.Seven
