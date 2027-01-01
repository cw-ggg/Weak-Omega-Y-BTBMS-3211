import R5ZCantorSmallRun
/-! The explicit three steps of changing the alphabet on a list of native zone values. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Cantor
open R5Z.Cantor.Small (Label score limit)
open Ordinal hiding zero
open scoped Ordinal
variable {α β γ : Type}

theorem Table.map_bind (xs : List α) (f : α → Option β) (g : β → Option γ) :
    (xs.mapM f).bind (List.mapM g) = xs.mapM (fun x => (f x).bind g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons (a:=x) (f:=fun x => (f x).bind g)]
    cases t : f x with
    | none => rfl
    | some b =>
      cases s : xs.mapM f with
      | none =>
        rw [← ih,s]
        cases h : g b <;> simp [h]
      | some bs =>
        rw [← ih,s]
        simp [List.mapM_cons]

theorem Table.map_same {xs : List α} {f g : α → Option β}
    (k : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons,k _ List.mem_cons_self,
      ih (fun _ m => k _ (List.mem_cons_of_mem _ m))]

namespace Codec
variable {C : Codec α} {D : Codec β} {N : Names α} {M : Names β}
variable [LinearOrder α] {xs : List α} {ys : List β}

/-- The two dictionaries have the same index order. The middle operation here translates
    individual values in that order. The outer head may also change the zone skeleton. -/
def byIndex (C : Codec α) (D : Codec β) (f : α → Option β) (xs : List α) := do
  let bs ← (C.directory xs).mapM f
  let small ← C.replace xs
  let target ← small.mapM (C.changeSmall D)
  target.mapM (D.rename (D.high bs))

namespace Ready
variable (p : C.Ready N) (q : D.Correct M) (n : Native N xs)
include p q n

theorem at_index {x : α} (m : x ∈ xs) :
    (C.lower (C.directory xs) x).bind (C.changeSmall D) = C.realizeIn D (C.directory xs) x := by
  have j := List.mem_map_of_mem (f:=C.read) m
  obtain ⟨t,r⟩ := Table.full j
  have v := p.normal_all n _ j
  obtain ⟨b,g,_,k,_⟩ := p.toCorrect.lower_zone (p.valid n) v r
  change Table.compress (C.directory xs) (C.read x) = some t at r
  rw [g,Option.bind_some,realizeIn,r,Option.bind_some]
  exact p.toCorrect.change_integer q k (Table.compressed (p.valid n) v r).1

theorem byIndex_eq (f : α → Option β) : C.byIndex D f xs = C.transport D f xs := by
  change ((C.directory xs).mapM f).bind (fun bs => (C.replace xs).bind (fun ts =>
    (ts.mapM (C.changeSmall D)).bind (List.mapM (D.rename (D.high bs))))) =
    ((C.directory xs).mapM f).bind (fun bs => xs.mapM (C.fill D (C.directory xs) bs))
  cases (C.directory xs).mapM f with
  | none => rfl
  | some bs =>
    rw [Option.bind_some,Option.bind_some,← Option.bind_assoc,replace,Table.map_bind]
    have e : xs.mapM (fun x => (C.lower (C.directory xs) x).bind (C.changeSmall D)) =
        xs.mapM (C.realizeIn D (C.directory xs)) := by
      apply Table.map_same
      exact fun _ m => p.at_index q n m
    rw [e,Table.map_bind];rfl

end Ready
end Codec
end R5Z.Cantor
