import R5ZCantorUnassign
/-! The native read budgets and the actual height of the forest suffice to write all layers. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Cantor.Named
open R5Z.ChargeLabel (Layer budget)
variable {H α : Type} {C : Codec α} {N : Names α} {w : Books H α}
variable {ts : List (Named H α)} {us : List Layer} {n k : ℕ} {u : Layer} {t : Named H α}

def fuel (C : Codec α) (n : ℕ) (ts : List (Named H α)) :=
  n + ((small n ts).map (fun x => (C.read x).budget)).foldl max 0

theorem fold_bound {xs : List ℕ} (i : ℕ) (h : k ∈ xs) : k ≤ xs.foldl max i := by
  have le (ys : List ℕ) (j : ℕ) : j ≤ ys.foldl max j := by
    induction ys generalizing j with
    | nil => exact le_rfl
    | cons a l ih => exact (le_max_left _ _).trans (ih _)
  induction xs generalizing i with
  | nil => contradiction
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl|e
    · exact (le_max_right _ _).trans (le _ _)
    exact ih _ e

variable [LinearOrder H] [LinearOrder α]

theorem Assigned.bound (e : Assigned C w t u) (p : C.Correct N) (v : Table.Valid N.score w.old)
    (s : Codec.Native N (values t)) (b : ∀ x ∈ values t, (C.read x).budget ≤ k) :
    budget u ≤ height t + k := by
  induction e with
  | @tail x a g =>
    obtain ⟨z,e'⟩ := s _ (List.mem_singleton_self _)
    subst x
    have h := (Table.compressed v (p.read z).1 g).1
    have q := depth_map (change_iff.mp ⟨_,g,rfl⟩)
    rw [budget,h.rebuild,← q]
    exact ((C.read _).bound.trans (b _ (List.mem_singleton_self _))).trans (Nat.le_add_left _ _)
  | @node h i a c u v _ _ _ l r =>
    change Codec.Native N (values a ++ values c) at s
    change ∀ x ∈ values a ++ values c, _ at b
    rw [List.forall_mem_append] at b
    have x := l (fun y j => s y (List.mem_append_left _ j)) b.1
    have y := r (fun z j => s z (List.mem_append_right _ j)) b.2
    change max (budget u) (budget v) + 1 ≤ max (height a) (height c) + 1 + k
    omega

theorem Indexed.budget_bound (z : Indexed C N w ts us) (p : C.Correct N)
    (h : ∀ t ∈ ts, height t ≤ n) (u) (m : u ∈ us) : budget u ≤ fuel C n ts := by
  obtain ⟨t,l,e⟩ := Table.memberRight z.paired m
  unfold fuel
  rw [low_eq h]
  refine le_trans ?_ (Nat.add_le_add_right (h t l) _)
  apply e.bound p z.valid
  · exact fun x k => z.native x (List.mem_flatMap.mpr ⟨_,l,k⟩)
  intro x k
  exact fold_bound _ (List.mem_map_of_mem (f:=fun x => (C.read x).budget)
    (List.mem_flatMap.mpr ⟨_,l,k⟩))

theorem restore_indices (p : C.Ready N) (b : Input N n ts) :
    (indexAll C n ts).bind (List.mapM (unassign C (books C n ts) (fuel C n ts))) = some ts := by
  obtain ⟨u,g,z⟩ := indexed p b
  rw [g,Option.bind_some]
  exact z.back p.toCorrect (z.budget_bound p.toCorrect b.depth)

end R5Z.Cantor.Named
