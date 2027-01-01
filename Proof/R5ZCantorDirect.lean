import R5ZCantorJoint
import R5ZCantorShorter
import R5ZCrownThin
import R5ZLetterRun
import R5ZSupportBT
/-! Direct outer arithmetic and the executable double-letter inputs of Translator::value. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Z.Cantor.Direct
open R5Translator (Translation EqualRank)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr)
open OmegaY.Normalization (generated_rank)
open OmegaY.PTO (rho)
open R5Z.Roots (raw)
open BTBMS (Forest)
open Weak (Word Pack)
open Ordinal hiding zero
open scoped Ordinal

def cnf := Weak.cnf CrownThin.primitive
def expand := Weak.expand StrongRun.strong CrownThin.crown

theorem read (x : GeneratedExpr) : Normal Y.score (cnf (raw x)).term ∧
    val Y.score (cnf (raw x)).term = rho x := Weak.read CrownThin.primitive_ok x

theorem write (s : Pack) (h : Normal Y.score s.term) :
    ∃ x : GeneratedExpr, expand s = raw x ∧ rho x = val Y.score s.term :=
  Weak.output Weak.strong_ok CrownThin.crownMap s h

theorem readback (x : GeneratedExpr) : expand (cnf (raw x)) = raw x :=
  CrownThin.expand_cnf Weak.strong_ok x

theorem writeback (s : Pack) (h : Normal Y.score s.term) : (cnf (expand s)).term = s.term :=
  CrownThin.cnf_expand Weak.strong_ok s h

theorem read_eq (x : GeneratedExpr) : (cnf (raw x)).term = (Weak.decompose (raw x)).term :=
  Weak.same_read CrownThin.primitive_ok Weak.prefix_ok x

theorem write_eq (s : Pack) (h : Normal Y.score s.term) : expand s = Weak.assemble s :=
  Weak.same_write Weak.strong_ok CrownThin.crownMap Weak.strong_ok Weak.crown_ok h

theorem compare (x y : GeneratedExpr) :
    before Ylt (cnf (raw x)) (cnf (raw y)) = true ↔ raw x < raw y :=
  Weak.compare_raw CrownThin.primitive_ok x y

/-- On a standard weak input only terms matter, even when reading budgets differ. -/
theorem independent (f : Translation) {a b : Pack} (p : Normal Y.score a.term)
    (g : a.term = b.term) (x : Forest) (h : BT.toB f a = some x) : BT.toB f b = some x := by
  obtain ⟨y,rfl,_⟩ := BT.soundB f p h
  obtain ⟨t,w,k⟩ := (BT.both f p y).mp h
  exact (BT.both f (g ▸ p) y).mpr ⟨t,w,k.trans g⟩

variable (f : Translation)

def forward (w : Word) := BT.toB f (cnf w)
def backward (z : Forest) := (BT.toY f z).map expand

theorem forward_eq (x : GeneratedExpr) : forward f (raw x) = Exchange.toOrdinary f (raw x) := by
  rw [forward,Exchange.weak_ok]
  apply Option.ext
  intro z
  exact ⟨independent f (read x).1 (read_eq x) z,
    independent f (Weak.decompose_rank x).1 (read_eq x).symm z⟩

theorem backward_eq (x : Cut) : backward f x.val.val = Exchange.toWeak f x.val.val := by
  rw [backward,Exchange.ordinary_ok,Exchange.candidate]
  cases e : BT.toY f x.val.val with
  | none => rfl
  | some t => rw [Option.map_some,Option.map_some,write_eq t (BT.soundY f e).1]

theorem inverse (x : GeneratedExpr) (y : Cut) :
    forward f (raw x) = some y.val.val ↔ backward f y.val.val = some (raw x) := by
  rw [forward_eq,backward_eq,Exchange.inverse]

theorem ordered (x y : GeneratedExpr) {b d : Forest}
    (p : forward f (raw x) = some b) (q : forward f (raw y) = some d) :
    raw x < raw y ↔ b < d := by
  rw [forward_eq] at p q
  exact Exchange.order f p q

theorem support (x : GeneratedExpr) : (∃ z, forward f (raw x) = some z) ↔
    ∀ w ∈ leaves (cnf (raw x)).term, ∃ z, f.toOrdinary w = some z := by
  rw [forward_eq,read_eq,Exchange.exactY]

theorem supportB (y : Cut) : (∃ w, backward f y.val.val = some w) ↔
    ∀ z ∈ leaves (BT.cnf y.val.val).term, ∃ w, f.toWeak z = some w := by
  rw [backward_eq,Exchange.exactB]

theorem totalY : (∀ x : GeneratedExpr, ∃ z, forward f (raw x) = some z) ↔
    ∀ x : GeneratedExpr, ω ^ rho x = rho x → ∃ z, f.toOrdinary (raw x) = some z := by
  simp_rw [forward_eq];exact Exchange.totalY f

theorem totalB : (∀ y : Cut, ∃ w, backward f y.val.val = some w) ↔
    ∀ y : Cut, ω ^ R y = R y → ∃ w, f.toWeak y.val.val = some w := by
  simp_rw [backward_eq];exact Exchange.totalB f

/-- Checks for arbitrary input strings. Neither arithmetic operation uses normalization. -/
def toOrdinary (w : Word) := if Weak.valid w then forward f w else none

def toWeak (z : Forest) : Option Word := do
  let w ← backward f z
  if toOrdinary f w = some z then some w else none

theorem ordinary_same (w : Word) : toOrdinary f w = Exchange.toOrdinary f w := by
  by_cases e : Weak.valid w = true
  · obtain ⟨x,rfl⟩ := (Weak.valid_iff w).mp e
    rw [toOrdinary,if_pos e,forward_eq]
  rw [toOrdinary,if_neg e,Exchange.toOrdinary,if_neg e]

theorem checked (z : Forest) (w : Word) :
    toWeak f z = some w ↔ backward f z = some w ∧ toOrdinary f w = some z := by
  cases e : backward f z with
  | none => simp [toWeak,e]
  | some a => by_cases v : toOrdinary f a = some z <;> simp [toWeak,e,v] <;> grind

theorem graph (w : Word) (z : Forest) : toOrdinary f w = some z ↔ toWeak f z = some w := by
  rw [checked,ordinary_same]
  refine ⟨fun p => ⟨?_,p⟩,And.right⟩
  obtain ⟨x,y,rfl,rfl,_⟩ := Exchange.forward f p
  rw [backward_eq];exact (Exchange.inverse f _ _).mp p

def translation : Translation where
  toOrdinary := toOrdinary f
  toWeak := toWeak f
  inverse := graph f
  sound := fun h => Exchange.forward f ((ordinary_same f _).symm ▸ h)

theorem weak_same (z : Forest) : toWeak f z = Exchange.toWeak f z := by
  apply Option.ext;intro w
  rw [← graph,← Exchange.inverse,ordinary_same]

theorem same : translation f = Exchange.translation f := by
  unfold translation Exchange.translation
  congr 1
  · exact funext (ordinary_same f)
  · exact funext (weak_same f)

theorem thin_support {s : Expr} (h : Thin.Shape s) (q : Letter.Relative s)
    {x : Word} (m : x ∈ leaves (Weak.thinLog CrownThin.primitive s.val).term) :
    ∃ a : Expr, a.val = x ∧ Letter.Epsilon a ∧
      (StrongRun.strong x).length ≤ s.val.length ∧
      ∀ d ∈ LetterRun.entry x, d.length < s.val.length := by
  have r := Weak.read_log CrownThin.primitive_ok h q
  have p := Weak.read_log Weak.prefix_ok h q
  rw [Normal.unique Y.identify r.1 p.1 (r.2.trans p.2.symm)] at m
  obtain ⟨a,rfl,g,u,k⟩ := Weak.short_leaves h q m
  exact ⟨a,rfl,g,u,k _ (LetterRun.correct g)⟩

end R5Z.Cantor.Direct
