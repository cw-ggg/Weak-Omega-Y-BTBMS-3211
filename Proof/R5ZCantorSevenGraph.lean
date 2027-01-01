import R5ZCantorFirstHead
/-! Exact rank graph for the real-head restriction on arbitrary raw inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Cantor.Queries.Seven
open R5ZSiteMin (SY SB)
open Site (transportY transportB)
open Weak (Word)
open BTBMS (Forest)
open R5Translator (Translation EqualRank)
open Roots (raw)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)

def out := transportY leastY
def back := transportB leastB

theorem within {x : Word} {y : Forest} (h : Fixed Y x)
    (e : weak.convert out R5ZSupportBT.joinLetters x = some y) : Y.score x < bound := by
  rw [weak_step.equation _ _ h] at e
  obtain ⟨_,t,_⟩ := Option.map_eq_some_iff.mp e
  apply (cut_leaf h).mp
  intro d m
  obtain ⟨b,_,u⟩ := Table.memberLeft (Table.map_iff.mp t) m
  exact R5ZSiteMin.onlyY ((words.valid h).2.1 _ m) u

theorem necessary {x : Word} {y : Forest} (e : checkY out x = some y) :
    ∃ s : GeneratedExpr, raw s = x ∧ Restricted weak Codec.words SY x := by
  unfold checkY at e
  split at e
  · next h =>
    obtain ⟨s,rfl⟩ := (Weak.valid_iff _).mp h
    obtain ⟨_,k,_⟩ := Option.map_eq_some_iff.mp e
    refine ⟨s,rfl,?_⟩
    intro z i
    obtain ⟨t,r⟩ := accepts.mp ⟨_,k⟩ z i
    have n : Fixed Y z := (supported (Direct.read s).1 _ i).1
    exact (cut_leaf n).mpr (within n r)
  contradiction

theorem graph (x : Word) (y : Forest) :
    checkY out x = some y ↔ EqualRank x y ∧ Y.score x < bound := by
  constructor
  · intro e
    obtain ⟨s,rfl,h⟩ := necessary e
    exact ⟨(R5ZSiteMin.letters.cut_graphY ycut bcut s h y).mp e,by rw [y_score];exact (cut_raw s).mp h⟩
  rintro ⟨⟨s,t,rfl,rfl,k⟩,v⟩
  rw [y_score] at v
  exact (R5ZSiteMin.letters.cut_graphY ycut bcut s ((cut_raw s).mpr v) _).mpr ⟨s,t,rfl,rfl,k⟩

theorem inverse (x : Word) (y : Forest) :
    checkY out x = some y ↔ checkBT out back y = some x := by
  refine ⟨fun e => ?_,fun e => (checked.mp e).2⟩
  obtain ⟨s,rfl,h⟩ := necessary e
  obtain ⟨t,k,_,_,i⟩ := R5ZSiteMin.letters.cut_checkY ycut bcut s h
  obtain rfl := Option.some.inj (e.symm.trans k)
  exact i

def program : Translation where
  toOrdinary := checkY out
  toWeak := checkBT out back
  sound e := ((graph _ _).mp e).1
  inverse := inverse

theorem right_edge : B.score endB = bound := by
  obtain ⟨s,t,i,j,k⟩ := edge
  rw [bound,← i,← j,y_score,b_score,k]

theorem reverse_graph (y : Forest) (x : Word) :
    program.toWeak y = some x ↔ EqualRank x y ∧ B.score y < bound := by
  rw [← program.inverse]
  have e (w : EqualRank x y) : Y.score x = B.score y := by
    obtain ⟨s,t,rfl,rfl,i⟩ := w
    rw [y_score,b_score,i]
  exact (graph _ _).trans (and_congr_right (fun w => by rw [e w]))

theorem blocked : program.toOrdinary endY = none ∧ program.toWeak endB = none := by
  constructor
  · cases e : program.toOrdinary endY with
    | none => rfl
    | some y => exact (lt_irrefl _ ((graph _ _).mp e).2).elim
  cases e : program.toWeak endB with
  | none => rfl
  | some x => exact (right_edge.not_lt ((reverse_graph _ _).mp e).2).elim
end R5Z.Cantor.Queries.Seven
