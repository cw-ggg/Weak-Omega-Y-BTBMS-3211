import R5ZHZYMountainSource
/-! 山图中可见的原生父边。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZHZYMountain
open OneY OneY.Numeric OneY.RootGeometry OneY.RootIndexed OneY.Normalization
open ZeroY (Expr)

abbrev Edge (s : Expr) (i r v p : Nat) := ((graph s i).row r).parent v = some p
abbrev root (s : Expr) (i r v : Nat) := (graph s i).rootAt r v
abbrev last (s : Expr) := length s - 1

variable {s : Expr} {z : RootAddress} {n i r v p j : Nat}

theorem root_le (a : Edge s i r v p) : root s i r v ≤ p := by
  unfold root
  rw [(graph s i).rootAt_of_parent a]
  exact (graph s i).rootAt_le r p

theorem root_strict {u : Nat} (a : Edge s i r v p) (l : u < r) : root s i u v < root s i r v :=
  (graph s i).rootAt_strict_mono l (Nat.le_of_lt ((graph s i).parent_source a))

theorem control (h : Bad s z) : Edge s z.layer z.row (last s) z.column := (Bad.edge h).1

/-- 同份来源含固定前缀及缝的右读法。左读法必须使用严格更低的层或行。 -/
theorem trace (h : Bad s z) (w : j < length (expand s n)) (a : Edge (expand s n) i r j p) :
    ∃ v b u q, (v < last s ∧ b ≤ n ∨ v = last s ∧ b < n ∧
        (i < z.layer ∨ i = z.layer ∧ u < z.row)) ∧
      Edge s i u v q ∧ (z.layer ≤ i → u = r) ∧
      j = move z.column (last s) b v ∧ p = move z.column (last s) b q ∧
      root (expand s n) i r j ≤ move z.column (last s) b (root s i u v) := by
  have g := h.agree n
  have e : ((Bad.copies h i).row r).parent j = some p := (g i r j w).symm.trans a
  unfold root
  rw [g.root w]
  rcases Nat.lt_or_ge j (last s) with jl|jl
  · refine ⟨j,0,r,p,.inl ⟨jl,Nat.zero_le _⟩,(h.agree_start i r j jl).symm.trans e,
      fun _ => rfl, (move_zero ..).symm, (move_zero ..).symm,?_⟩
    rw [h.agree_start.root jl,move_zero]
    exact Nat.le_refl _
  have w' := w
  rw [h.width] at w'
  obtain ⟨v,b,u,tag,keep,alive,cop⟩ := copied (Bad.edge h) jl w' ((Bad.copies h i).parent_source e)
  obtain ⟨q,old⟩ := (graph s i).parent_exists _ _ alive
  refine ⟨v,b,u,q,tag,old,keep,cop.2.2.1,?_,?_⟩
  · have t := cop.2.1
    change (((Bad.copies h i).row r).parent j).getD j =
      (Bad.coords h).parentCopy b ((((graph s i).row u).parent v).getD v) at t
    rw [e,old] at t
    exact t
  rcases cop.2.2.2 with eq|⟨lt,le⟩
  · exact Nat.le_of_eq eq
  change (Bad.copies h i).rootAt r j < (Bad.coords h).y + b*(Bad.coords h).length at lt
  change (Bad.coords h).y ≤ (graph s i).rootAt u v at le
  change _ ≤ (Bad.coords h).parentCopy b _
  rw [(Bad.coords h).parentCopy_bad b le]
  exact Nat.le_trans (Nat.le_of_lt lt) (Nat.add_le_add_right le _)
end R5ZHZYMountain
