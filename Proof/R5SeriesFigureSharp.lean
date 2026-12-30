import R5SeriesFigureLand

/-! 对同一固定母项，首下标决定可以统一保证的精确深度。 -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace R5Series.Figure.Nest
open R5Translator (EqualRank Translation blocks)
variable {K j m n : ℕ} {p : Data}

theorem row_zeros (K m : ℕ) : track (Power.row K m) (List.replicate (m+1) 0) = Power.root K := by
  induction m with
  | zero => exact Power.origin K
  | succ m ih => rw [List.replicate_succ,track_cons,Power.lower,ih]

theorem last_zero (b : Last j p) (m : ℕ) :
    track (source j p) (m :: List.replicate (m+1) 0) = Floor.edge j p := by
  rw [(interval b m _ (by simp)).1,row_zeros];rfl

theorem beyond (b : Last j p) (m : ℕ) :
    track (source j p) (m :: List.replicate (m+2) 0) = next (Floor.edge j p) 0 := by
  rw [List.replicate_succ',← List.cons_append,track,List.foldl_append]
  exact congrArg (fun q => next q 0) (last_zero b m)

theorem breaks (b : Last j p) (m : ℕ) :
    let q := track (source j p) (m :: List.replicate (m+2) 0)
    ¬ EqualRank q.1 q.2 := by
  rw [beyond b];exact Floor.mismatch b

def Uniform (p : Data) (m n : ℕ) := ∀ u : List ℕ, u.length ≤ n →
  let q := track p (m::u)
  EqualRank q.1 q.2

theorem sharp (b : Last j p) (m n : ℕ) : Uniform (source j p) m n ↔ n ≤ m+1 := by
  constructor
  · intro h
    exact le_of_not_gt fun t => breaks b m (h _ (by rw [List.length_replicate];omega))
  intro h u v
  exact (arbitrary_depth b m u (v.trans h)).2.2

def Covered (t : Translation) (p : Data) (m n : ℕ) := ∀ u : List ℕ, u.length ≤ n →
  let q := track p (m::u)
  t.toOrdinary q.1 = some q.2 ∧ t.toWeak q.2 = some q.1

theorem necessary (b : Last j p) (t : Translation) (a : Covered t (source j p) m n) : n ≤ m+1 :=
  (sharp b _ _).mp (fun u h => t.sound (a u h).1)

theorem optimal (b : Last j p) (m n : ℕ) : Covered blocks (source j p) m n ↔ n ≤ m+1 := by
  refine ⟨necessary b _,fun h u v => ?_⟩
  have g := arbitrary_depth b m u (v.trans h)
  exact ⟨g.1,g.2.1⟩

theorem computed (K i m n : ℕ) :
    Covered blocks (source (3+i) (basePoint K i)) m n ↔ n ≤ m+1 := optimal (base_last K i).1 m n

end R5Series.Figure.Nest
