import R5ZHistPrefixShift
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}

theorem emptyQuiet (g : Port) (n : ℕ) (m : Scope) : (protect g n m).cut Tree.empty = none := by
  cases n with
  | zero => rfl
  | succ n => rw [protect_succ];rfl

theorem bareQuiet (h : m.good g.x) (n p : ℕ) (l : Column)
    (u : amount (priceRow m.z l ++ [(p,Tree.empty)]) ≤ two) :
    (payment g m (protect g n m.inner) l).cut (fee p Tree.empty) = none := by
  change ((inside _ _ _ _ _).cut Tree.empty).map _ = _
  rw [paid n h,if_neg,emptyQuiet];rfl
  intro k
  rw [Gate.test,Bool.and_eq_true,decide_eq_true_eq] at k
  have e : g.low ≤ amount (priceRow m.z l ++ [(p,Tree.empty)]) :=
    k.2.2.1
  exact g.lower_high.not_ge (e.trans u)

theorem pairQuiet (h : m.good g.x) (n z p : ℕ) :
    (line g m (protect g n m.inner)).cut (tokens (pair z p)) = none := by
  change Pass.scan _ [] (fee z Tree.empty :: fee p Tree.empty :: []) = _
  rw [Pass.no (bareQuiet h n z [] (OY.pre_le [Tree.empty] [Tree.empty])),
    Pass.no (bareQuiet h n p ([] ++ [ofLex (fee z Tree.empty)]) le_rfl)];rfl

theorem floorQuiet (h : m.good g.x) (n : ℕ) : (protect g n m.inner).cut (mount m.z g.lo) = none := by
  rw [Port.lo,floorLast]
  split
  · cases n with
    | zero => rfl
    | succ n =>
      rw [protect_succ]
      apply Option.map_eq_none_iff.mpr
      let f := fun v : Scope => line g v (protect g n v.inner)
      have y (v : Scope) (a : v.good g.x) (P : Stack) (u : ∀ c ∈ P, ∃ p, c = pair m.z p) :
          Series.run f (advance g) v (board P) = none := by
        induction P generalizing v with
        | nil => rfl
        | cons c P ih =>
          obtain ⟨p,rfl⟩ := u _ List.mem_cons_self
          change Series.run f _ _ (tokens _ :: board P) = _
          rw [Series.skipped f _ (pairQuiet a n _ _),ih _ (advance_good a _) (fun c t => u c (List.mem_cons_of_mem _ t))];rfl
      apply y _ (Scope.deeper h)
      intro c k
      change c ∈ (mount m.z (floorFee _ g.x)).cols at k
      rw [floor_cols,List.mem_append,List.mem_singleton] at k
      exact k.elim (fun w => ⟨_,(List.mem_replicate.mp w).2⟩) (fun w => ⟨_,w⟩)
  exact shield n (Scope.deeper h) (silent_mount h 0)
end R5Z.HistPrefix
