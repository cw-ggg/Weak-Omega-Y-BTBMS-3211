import R5ZHistPrefixPayment
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}

/-- 单行中完整的共同前段。未触界时保留两份任意后缀。 -/
theorem rowPart (h : Sync w d g j m v) (l c : Column)
    (r : ∀ H, (protect j n v.inner).cut (shift w d H) = ((protect g n m.inner).cut H).map (shift w d))
    (L M : Fees Forest) :
    let f := payment g m (protect g n m.inner)
    let t := payment j v (protect j n v.inner)
    let a := Pass.scan f l (tokens c ++ L)
    let b := Pass.scan t (move w d l) (tokens (move w d c) ++ M)
    (∃ u, a = some (tokens u) ∧ b = some (tokens (move w d u))) ∨
    (a = (Pass.scan f (l ++ c) L).map (tokens c ++ ·) ∧
     b = (Pass.scan t (move w d (l ++ c)) M).map (tokens (move w d c) ++ ·)) := by
  induction c generalizing l with
  | nil =>
    right;simp [move,mapCol_eq_map,tokens]
  | cons a c ih =>
    obtain ⟨p,H⟩ := a
    let f := payment g m (protect g n m.inner)
    let t := payment j v (protect j n v.inner)
    have u : (f l).cut (fee p H) = ((inside g m (protect g n m.inner) l p).cut H).map (fee p) := rfl
    have y : (t (move w d l)).cut (fee (shiftVal w d p) (shift w d H)) =
        ((inside g m (protect g n m.inner) l p).cut H).map (fun K => fee (shiftVal w d p) (shift w d K)) := by
      rw [← Function.comp_def,← Option.map_map,← oneSlot h l p H (r H)];rfl
    change (∃ u, Pass.scan f l (fee p H :: (tokens c ++ L)) = some (tokens u) ∧
      Pass.scan t (move w d l) (fee (shiftVal w d p) (shift w d H) :: (tokens (move w d c) ++ M)) = _) ∨ _
    cases e : (inside g m (protect g n m.inner) l p).cut H with
    | some K =>
      rw [e,Option.map_some] at u y
      left;exact ⟨[(p,K)],Pass.yes u _,Pass.yes y _⟩
    | none =>
      rw [e,Option.map_none] at u y
      have a := Pass.no u (tokens c ++ L)
      have b := Pass.no y (tokens (move w d c) ++ M)
      have z : move w d l ++ [ofLex (fee (shiftVal w d p) (shift w d H))] = move w d (l ++ [(p,H)]) :=
        (move_end_many _ _ _ _ _).symm
      rw [z] at b
      rcases ih (l ++ [(p,H)]) with ⟨u,h1,h2⟩|⟨h1,h2⟩
      · left
        refine ⟨(p,H)::u,a.trans (congrArg (Option.map (fee p H :: ·)) h1),
          b.trans (congrArg (Option.map (fee (shiftVal w d p) (shift w d H) :: ·)) h2)⟩
      right
      rw [List.append_assoc,List.singleton_append] at h1 h2
      exact ⟨a.trans ((congrArg (Option.map (fee p H :: ·)) h1).trans (Option.map_map _ _ _)),
        b.trans ((congrArg (Option.map (fee (shiftVal w d p) (shift w d H) :: ·)) h2).trans (Option.map_map _ _ _))⟩

theorem rowShift (h : Sync w d g j m v) (c : Column)
    (r : ∀ H, (protect j n v.inner).cut (shift w d H) = ((protect g n m.inner).cut H).map (shift w d)) :
    let a := (line g m (protect g n m.inner)).cut (tokens c)
    let b := (line j v (protect j n v.inner)).cut (tokens (move w d c))
    (∃ u, a = some (tokens u) ∧ b = some (tokens (move w d u))) ∨ (a = none ∧ b = none) := by
  have t := rowPart h [] c r [] []
  simp only [List.append_nil] at t
  exact t
end R5Z.HistPrefix
