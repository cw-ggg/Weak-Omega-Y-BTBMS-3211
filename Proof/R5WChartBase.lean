import R5WRegisterStamp

/-! Actual cuts are a subset of the five-row address space. Repeated occurrences
at one price give just one left cut and one right cut. -/
set_option autoImplicit false
namespace R5WChart
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WRegister R5WDescent
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n : ℕ}

/-- The positive, paid prefix occurrences. No order or injectivity on X is needed. -/
structure Source (H : HeadData V) (n : ℕ) (X : Type) where
  code : X → U
  bound : U
  cover : ∀ u, Mem V u bound ↔ ∃ x, code x = u
  key : X → R5WClock.Key H n
  read : ∀ i, Eval V {code} mark (fun x => key x i)

abbrev Longer (H : HeadData V) (k : Num V) := HeadClock.cast H (num H 1) < HeadClock.cast H k

def site (j : Fin 5) (q : R5WClock.Key H n) (b : Bool) : Address H n := toLex (j,toLex (q,b))

def single (H : HeadData V) (n : ℕ) (j : Fin 5) : Address H n :=
  site j (toLex fun _ => zero H) false

variable (P : Source H n X)

def Used (a : Address H n) : Prop :=
  a = single H n 0 ∨ (∃ k, Longer H k ∧ ∃ b, a = site 1 (R5WClock.bare H n k) b) ∨
  a = single H n 2 ∨ (∃ x b, a = site 3 (P.key x) b) ∨ a = single H n 4

abbrev Event := {a // Used P a}

def first : Event P := ⟨single H n 0,.inl rfl⟩
def empty (k : Num V) (h : Longer H k) (b : Bool) : Event P :=
  ⟨_,.inr (.inl ⟨k,h,b,rfl⟩)⟩
def middle : Event P := ⟨single H n 2,.inr (.inr (.inl rfl))⟩
def paid (x : X) (b : Bool) : Event P := ⟨_,.inr (.inr (.inr (.inl ⟨x,b,rfl⟩)))⟩
def last : Event P := ⟨single H n 4,.inr (.inr (.inr (.inr rfl)))⟩

theorem cases_event (e : Event P) :
    e = first P ∨ (∃ k h b, e = empty P k h b) ∨ e = middle P ∨
    (∃ x b, e = paid P x b) ∨ e = last P := by
  rcases e.property with a|⟨k,h,b,a⟩|a|⟨x,b,a⟩|a
  · exact .inl (Subtype.ext a)
  · exact .inr (.inl ⟨k,h,b,Subtype.ext a⟩)
  · exact .inr (.inr (.inl (Subtype.ext a)))
  · exact .inr (.inr (.inr (.inl ⟨x,b,Subtype.ext a⟩)))
  exact .inr (.inr (.inr (.inr (Subtype.ext a))))

def row (e : Event P) := (ofLex e.val).1
def key (e : Event P) := (ofLex (ofLex e.val).2).1
def side (e : Event P) := (ofLex (ofLex e.val).2).2

theorem lt_iff (u e : Event P) : u < e ↔ row P u < row P e ∨ row P u = row P e ∧
    (key P u < key P e ∨ key P u = key P e ∧ side P u < side P e) := by
  change u.val < e.val ↔ _
  simp only [Prod.Lex.lt_iff,row,key,side]

theorem by_row {u e : Event P} (l : row P u < row P e) : u < e := (lt_iff P u e).mpr (.inl l)

theorem bottom (e : Event P) : first P ≤ e := by
  rcases cases_event P e with rfl|⟨k,h,b,rfl⟩|rfl|⟨x,b,rfl⟩|rfl
  · exact le_rfl
  all_goals apply le_of_lt; apply by_row; simp only [row,first,empty,middle,paid,last,site,single,ofLex_toLex]; decide

theorem top (e : Event P) : e ≤ last P := by
  rcases cases_event P e with rfl|⟨k,h,b,rfl⟩|rfl|⟨x,b,rfl⟩|rfl
  case inr.inr.inr.inr => exact le_rfl
  all_goals apply le_of_lt; apply by_row; simp only [row,first,empty,middle,paid,last,site,single,ofLex_toLex]; decide

theorem paid_lt (x y : X) (b c : Bool) : paid P x b < paid P y c ↔
    P.key x < P.key y ∨ P.key x = P.key y ∧ b < c := by
  rw [lt_iff]
  simp [paid,site,row,key,side]

theorem empty_lt (k l : Num V) (h : Longer H k) (g : Longer H l) (b c : Bool) :
    empty P k h b < empty P l g c ↔ HeadClock.cast H k < HeadClock.cast H l ∨ k = l ∧ b < c := by
  letI := numOrder H
  rw [lt_iff]
  simp only [empty,site,row,key,side,ofLex_toLex,lt_self_iff_false,false_or,true_and,
    (R5WClock.bare_strict H n).injective.eq_iff]
  exact or_congr (R5WClock.bare_strict H n).lt_iff_lt Iff.rfl

end
end R5WChart
