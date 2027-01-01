import R5ZHZYMountainTrace
/-! 同份、冻结、跨缝分数在实际有限孩子上的统一读法。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5ZHZYMountain
open OneY OneY.Numeric OneY.Normalization OneY.PairPTO OneY.PairPTO.Native
open OneY.PairPTO.Native.Blocks

variable {s : ZeroY.Expr} {z : RootAddress} {i r v p b n : Nat}

abbrev T (s : ZeroY.Expr) (i : Nat) := scores (word s) i
abbrev shifted (s : ZeroY.Expr) (z : RootAddress) (b : Nat) := move z.column (last s) b
abbrev lifted (s : ZeroY.Expr) (z : RootAddress) (i b : Nat) :=
  raised (T s i) z.column (last s) z.layer i b

theorem actual (h : Bad s z) (l : v < length (expand s n)) :
    T (expand s n) i p v = score (Bad.copies h i) p v := by
  have w : s.values.length = last s + 1 := by
    have a := h.nonempty
    unfold last length at *
    omega
  exact paid_score w (Bad.edge h) h n l
theorem same_score (h : Bad s z) (pv : p ≤ v) (vx : v < last s)
    (l : shifted s z b v < length (expand s n)) :
    T (expand s n) i (shifted s z b p) (shifted s z b v) = lifted s z i b p v := by
  rw [actual h l]
  unfold shifted move
  by_cases pc : p < z.column
  · rw [if_pos pc]
    have fixed : lifted s z i b p v = T s i p v := by
      simp [lifted,raised,Score.branch,Nat.not_le_of_lt pc]
    rw [fixed]
    split
    · exact first (Bad.edge h) i pv vx
    · next a => exact frozen (Bad.edge h) i b pc (Nat.le_of_not_gt a) vx
  rw [if_neg pc,if_neg (by omega : ¬ v < z.column)]
  exact within (Bad.edge h) i b (Nat.le_of_not_gt pc) pv vx

theorem seam_score (h : Bad s z) (cp : z.column ≤ p) (px : p < last s)
    (l : shifted s z b (last s) < length (expand s n)) :
    T (expand s n) i (shifted s z b p) (shifted s z b (last s)) =
      min (Score.cap (lifted s z i b) (last s) z.layer z.row i) (lifted s z i b p (last s)) := by
  rw [actual h l]
  unfold shifted move
  rw [if_neg (Nat.not_lt_of_ge cp),if_neg (by omega : ¬ last s < z.column)]
  exact end_seam (Bad.edge h) i b cp px

theorem full (e : Edge s 1 r v p) : T s 0 p v = T s 0 p p := by
  have pv := ((graph s 1).row r).parent_left e
  have a : r < T s 1 p v := (score_iff _ (Nat.ne_of_lt pv)).mpr (.direct e)
  exact lower (word s) (Nat.lt_succ_self _) pv (Nat.lt_of_le_of_lt (Nat.zero_le _) a)
end R5ZHZYMountain
