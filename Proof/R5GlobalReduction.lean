import R5GlobalCore
import R5GlobalNest

/-! 剩余主项上的成功与双向全域性等价。嵌套程序的主项闭包。 -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace R5Global.Closure
open R5Translator (Translation EqualRank)
open R5Series.Figure (Data raw)
open R5WReselectReview (Cut)
open BTBMS (Forest)
variable (g : Translation) {p q : Data}

def SolvesB := ∀ x : Cut, CoreB x → ∃ s, g.toWeak x.val.val = some s

theorem solves_iff : Solves g ↔ SolvesB g := by
  constructor
  · intro h x c
    obtain ⟨s,rfl⟩ := R5WEquality.iso.surjective x
    have e := R5HighIntegrate.rank R5WEquality.iso s
    have t := coreB_iff.mp c
    rw [e] at t
    obtain ⟨y,w⟩ := h s (core_iff.mpr t)
    have u := (g.sound w).identify (show EqualRank s.val.val (R5WEquality.iso s).val.val from
      ⟨_,_,rfl,rfl,e.symm⟩)
    rw [← u.mp rfl];exact ⟨_,(g.inverse _ _).mp w⟩
  intro h s c
  have e := R5HighIntegrate.rank R5WEquality.iso s
  have t := core_iff.mp c
  rw [← e] at t
  obtain ⟨w,a⟩ := h _ (coreB_iff.mpr t)
  have r := (g.inverse _ _).mpr a
  have u := (g.sound r).identify (show EqualRank s.val.val (R5WEquality.iso s).val.val from
    ⟨_,_,rfl,rfl,e.symm⟩)
  rw [← u.mpr rfl];exact ⟨_,r⟩

theorem total_back : Total (run g) ↔ SolvesB g := (total_iff g).trans (solves_iff g)

theorem zero : Domain g ([],.empty) := .final ((Translation.merge_iff nil g [] .empty).mpr (.inl rfl))

theorem term (h : Power g p) : Domain g p := by
  have a : join p ([],.empty) = p := by
    apply Prod.ext
    · exact List.append_nil _
    change BTBMS.Tree.node (p.2.cols ++ []) = p.2
    rw [List.append_nil];cases p.2;rfl
  have l : ([] : List ℕ) < p.1 ++ [2] := by cases p.1 <;> exact List.Lex.nil
  exact a ▸ add g h (zero g) l

def iterateCap (p : Data) (n : ℕ) := Nat.rec (motive:=fun _ => Data) p (fun _ y => cap y) n

theorem times (h : Power g p) (n : ℕ) : Power g (iterateCap p n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact .up ih

end R5Global.Closure

namespace R5Global.Combined
open R5Translator (Translation EqualRank)
open R5Series.Figure (Data)
open BTBMS (Forest)
variable {p : Data}

def source := Nested.base.merge Nested.heads.toTranslation

def sums := Closure.run source

abbrev Domain := Closure.Domain source

theorem extend (h : Nested.Domain p) : Domain p := by
  induction h with
  | final e => exact Closure.old source ((Translation.merge_iff _ _ _ _).mpr (.inl e))
  | up _ ih => exact .up ih
  | @add a b e _ l ih =>
    have t := (Nested.heads.room e).atom
    exact Closure.add source (Closure.base source (p:=a) ((Translation.merge_iff _ _ _ _).mpr (.inr e)) t) ih l

theorem graph (s : List ℕ) (x : Forest) : sums.toOrdinary s = some x ↔ Domain (s,x) :=
  Closure.graph source _ _

theorem inverse (s : List ℕ) (x : Forest) : sums.toOrdinary s = some x ↔ sums.toWeak x = some s :=
  sums.inverse _ _

theorem pair (h : Domain p) : sums.toOrdinary p.1 = some p.2 ∧ sums.toWeak p.2 = some p.1 ∧
    EqualRank p.1 p.2 := Closure.pair source h

theorem powers (h : Nested.heads.Pair p) (n : ℕ) : Domain (Closure.iterateCap p n) :=
  Closure.term source (Closure.times source (Closure.base source (p:=p)
    ((Translation.merge_iff _ _ _ _).mpr (.inr h)) (Nested.heads.room h).atom) n)

theorem low (n : ℕ) : Domain (Closure.iterateCap ([1],.node [[]]) n) :=
  Closure.term source (Closure.times source (Closure.one _) n)

end R5Global.Combined
