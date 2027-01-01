import R5ZCantorQueryValue
/-! Both directions on raw inputs. The only assumptions are local to letters
    over one or two finite tables. No pre-existing partial translation is an input. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries
open Weak (Word)
open BTBMS (Forest)
open R5Translator (Translation EqualRank)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
open Roots (raw)

abbrev WeakMap := BlockMap Word Forest
abbrev OrdinaryMap := BlockMap Forest Word

def towardBT (g : WeakMap) := weak.value Codec.words Codec.forests g R5ZSupportBT.joinLetters
def towardY (j : OrdinaryMap) := ordinary.value Codec.forests Codec.words j YRestore.restoreY

def checkY (g : WeakMap) (x : Word) := if Weak.valid x then towardBT g x else none

def checkBT (g : WeakMap) (j : OrdinaryMap) (y : Forest) : Option Word := do
  let x ← towardY j y
  if checkY g x = some y then some x else none

abbrev Letters (g : WeakMap) (j : OrdinaryMap) :=
  Pair weak Y R5ZYFirst.Native ordinary B R5ZSupportBT.Supplied g j

variable {g : WeakMap} {j : OrdinaryMap} {x : Word} {y : Forest}

theorem checked : checkBT g j y = some x ↔ towardY j y = some x ∧ checkY g x = some y := by
  cases e : towardY j y with
  | none => simp [checkBT,e]
  | some a => by_cases v : checkY g a = some y <;> simp [checkBT,e,v] <;> grind

namespace Letters
variable (h : Letters g j)
include h

theorem native (s : GeneratedExpr) (t : Cut) :
    (towardBT g (raw s) = some t.val.val ↔ OmegaY.PTO.rho s = R5TriProbe.R t) ∧
    (towardY j t.val.val = some (raw s) ↔ OmegaY.PTO.rho s = R5TriProbe.R t) :=
  h.values words forests Codec.words_ok Codec.forests_ok s t

theorem graphY (x : Word) (y : Forest) : checkY g x = some y ↔ EqualRank x y := by
  constructor
  · intro p
    unfold checkY at p
    split at p
    · next v =>
      obtain ⟨s,rfl⟩ := (Weak.valid_iff _).mp v
      obtain ⟨t,q,e⟩ := h.from_left words forests Codec.words_ok Codec.forests_ok s
      exact ⟨s,t,rfl,Option.some.inj (q.symm.trans p),e⟩
    contradiction
  rintro ⟨s,t,rfl,rfl,e⟩
  rw [checkY,if_pos ((Weak.valid_iff _).mpr ⟨s,rfl⟩)]
  exact (h.native s t).1.mpr e

theorem graphBT (y : Forest) (x : Word) : checkBT g j y = some x ↔ EqualRank x y := by
  rw [checked,h.graphY]
  refine ⟨And.right,fun e => ⟨?_,e⟩⟩
  obtain ⟨s,t,rfl,rfl,k⟩ := e
  exact (h.native s t).2.mpr k

theorem acceptsY (x : Word) : (∃ y, checkY g x = some y) ↔ ∃ s : GeneratedExpr, raw s = x := by
  constructor
  · rintro ⟨y,p⟩
    obtain ⟨s,_,e,_⟩ := (h.graphY x y).mp p
    exact ⟨_,e⟩
  rintro ⟨s,rfl⟩
  obtain ⟨t,q,e⟩ := h.from_left words forests Codec.words_ok Codec.forests_ok s
  exact ⟨_,(h.graphY _ _).mpr ⟨s,t,rfl,rfl,e⟩⟩

theorem acceptsBT (y : Forest) : (∃ x, checkBT g j y = some x) ↔ ∃ t : Cut, t.val.val = y := by
  constructor
  · rintro ⟨x,p⟩
    obtain ⟨_,t,_,e,_⟩ := (h.graphBT y x).mp p
    exact ⟨t,e⟩
  rintro ⟨t,rfl⟩
  obtain ⟨s,_,e⟩ := h.from_right words forests Codec.words_ok Codec.forests_ok t
  exact ⟨_,(h.graphBT _ _).mpr ⟨s,t,rfl,rfl,e.symm⟩⟩

theorem ordered {u : Word} {v : Forest} (e : checkY g x = some y) (l : checkY g u = some v) :
    x < u ↔ y < v := by
  obtain ⟨s,t,rfl,rfl,i⟩ := (h.graphY _ _).mp e
  obtain ⟨a,b,rfl,rfl,k⟩ := (h.graphY _ _).mp l
  rw [← R5Global.less s a,← R5TriProbe.compare t b,i,k]

def executable (h : Letters g j) : Translation where
  toOrdinary := checkY g
  toWeak := checkBT g j
  sound := (h.graphY _ _).mp
  inverse w t := (h.graphY w t).trans (h.graphBT t w).symm

end Letters
end R5Z.Cantor.Queries
