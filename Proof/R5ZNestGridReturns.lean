import R5ZNestGridValid
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
namespace R5ZNestGrid
open R5Z R5Z.Fee R5Z.Outer R5Z.Fee.Pieces.Forest.Relative.Cert
open R5ZSelfWriteY (Returns cells)
open OmegaY.Normalization.Scale Table
local instance : DecidableEq Addr := fun a b => LinearOrder.toDecidableEq a b
variable {n i j d q : ℕ}

def tag (i : ℕ) : Item := if i = 2 then entry 1 secondRow else
  if i = 3 then entry 2 publicRow else if i = 4 then entry 3 secondRow else
  if i = 5 then entry 4 (bare 4 0) else entry 5 secondRow

theorem symbol_at (l : 2 ≤ i) (h : i < n+6) : symbol (cells (grid n)) i = [tag i] := by
  unfold symbol recFlag
  rw [cells_at _ _ h]
  rcases (show i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ 6 ≤ i by omega) with rfl|rfl|rfl|rfl|a
  · rfl
  · rfl
  · rfl
  · rfl
  rw [min_eq_right a,tag,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rfl

theorem tag_high (l : 6 ≤ i) : tag i = entry 5 secondRow := by
  rw [tag,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem small : ∀ q ∈ List.range 5, ∀ i ∈ List.range 6, ∀ d ∈ List.range 6,
    1 ≤ q → q < i → 0 < d → (i ≠ 4 ∨ d ≠ 1) → tag (i+d) ≤ moved q d (tag i) := by
  decide +kernel

theorem raised_tag (a : 1 ≤ q) (l : q < i) (h : 0 < d) (u : i ≠ 4 ∨ d ≠ 1) :
    tag (i+d) ≤ moved q d (tag i) := by
  by_cases t : i < 6
  · by_cases k : d < 6
    · exact small q (List.mem_range.mpr (by omega)) i (List.mem_range.mpr t) d (List.mem_range.mpr k) a l h u
    have p : (ofLex (tag i)).1 = i-1 := by
      rcases (show i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with rfl|rfl|rfl|rfl <;> rfl
    rw [tag_high (by omega)]
    apply le_of_lt
    apply Prod.Lex.lt_iff.mpr
    left
    change 5 < OneY.Normalization.push q d (ofLex (tag i)).1
    rw [p,OneY.Normalization.push,if_neg (by omega)];omega
  rw [tag_high (by omega : 6 ≤ i+d),tag_high (by omega)]
  have k : 5 ≤ OneY.Normalization.push q d 5 := by unfold OneY.Normalization.push;split <;> omega
  rcases k.eq_or_lt with e|e
  · exact le_of_eq (ofLex.injective (Prod.ext e (by
      change secondRow = Addr.map (OneY.Normalization.push q d) secondRow
      have z : 1 < q := by unfold OneY.Normalization.push at e;split at e <;> omega
      simp [secondRow,Addr.map,OneY.Normalization.push,z])))
  exact le_of_lt (Prod.Lex.lt_iff.mpr (.inl e))

theorem tails (a : 1 ≤ q) (h : 0 < d) {m k : ℕ} (l : q < i) (e : j = i+d)
    (u : k < m) (v : j+k ≤ n+6) (ok : i ≠ 4 ∨ d ≠ 1) :
    (List.range' j k).map (symbol (cells (grid n))) <
      ((List.range' i m).map (symbol (cells (grid n)))).map (List.map (moved q d)) := by
  induction k generalizing i j m with
  | zero =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [List.range'_zero,List.range'_succ,List.map_nil,List.map_cons,List.map_cons];exact List.nil_lt_cons _ _
  | succ k ih =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [List.range'_succ,List.range'_succ,List.map_cons,List.map_cons,List.map_cons,List.cons_lt_cons_iff,
      symbol_at (i:=j) (by omega) (by omega),symbol_at (i:=i) (by omega) (by omega),List.map_singleton]
    rcases (raised_tag a l h ok).eq_or_lt with g|g
    · refine .inr ⟨by rw [e,g],ih (by omega) (by omega) (by omega) (by omega) ?_⟩
      by_contra z
      obtain ⟨rfl,rfl⟩ : i = 3 ∧ d = 1 := by omega
      rcases (show q=1 ∨ q=2 by omega) with rfl|rfl <;> revert g <;> decide +kernel
    exact .inl (List.cons_lt_cons_iff.mpr (.inl (by rw [e];exact g)))

theorem returns (n r : ℕ) (p : 1 ≤ r) : Returns (grid n) r := by
  rw [Returns,size]
  constructor
  · intro j m
    have k : ∀ i ∈ List.range 7, (symbol model i).Pairwise (· > ·) := by decide +kernel
    have t := k (min j 6) (List.mem_range.mpr (by omega))
    unfold symbol recFlag at t ⊢
    rw [cells_at n j (List.mem_range.mp m)];exact t
  simp only [check,List.all_eq_true,List.mem_range]
  intro q _ d _
  split
  next k =>
    obtain ⟨a,h,v,t⟩ := k
    rw [decide_eq_true_eq,rest,rest]
    apply tails (by omega) h (by omega) (by omega) (by omega) (by omega)
    by_contra z
    obtain ⟨rfl,rfl⟩ : q = 3 ∧ d = 1 := by omega
    rw [ret,low n 3 (by decide),low n (3+1) (by decide)] at t
    exact (show ret model 3 4 = false by decide +kernel).symm.trans t |> Bool.false_ne_true
  rfl

theorem ok (n : ℕ) : R5ZSelfWriteY.Valid (grid n) ∧ Returns (grid n) 2 ∧ Returns (grid n) 1 :=
  ⟨valid n,returns n 2 (by decide),returns n 1 le_rfl⟩
end R5ZNestGrid
