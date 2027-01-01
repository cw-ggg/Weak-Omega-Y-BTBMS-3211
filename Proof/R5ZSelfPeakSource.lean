import R5ZSelfWindow
import R5ZHZYMountainJoint
import R5ZHZYMountainShort
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
namespace R5ZSelfPeak
open OneY OneY.Numeric OneY.Normalization OneY.PairPTO Native R5ZHZYMountain
open OmegaY.Normalization.Bridge (read low_rank)
open OmegaY.PTO (rho)
open R5ZSelfRank (src)

def strong : ZeroY.Expr := ⟨[1,2,5,15,24,51],by simp [ZeroY.Legal]⟩

theorem value : rank strong = rho src := by
  obtain ⟨t,e,_,_,v⟩ := R5ZSelfRank.strong
  have l : OmegaY.Expansion.Dynamics.KeyDimension t 1 := by
    apply (OmegaY.Normalization.Low.rank_iff t).mpr
    have a := (OmegaY.Normalization.Bridge.small_standard _ src.property).mpr
      (by change src.val.val < [1,4];rw [R5ZSelfRank.left];decide)
    exact ⟨_,(low_rank _ a).trans ((OmegaY.Normalization.generated_rank src).trans v.symm)⟩
  rw [show strong = read t from ZeroY.Expr.ext e.symm]
  exact (low_rank _ l).trans v

theorem bad : Bad strong ⟨1,2,4⟩ := by decide +kernel

abbrev row (n : ℕ) := expand strong n

theorem size (n : ℕ) : length (row n) = 5+n := by
  rw [row,bad.width];change 5+n*1 = _;rw [Nat.mul_one]

theorem heights (n v : ℕ) (l : v < length (row n)) :
    (graph (row n) 1).height v = min (v-1) 2 ∧
    (graph (row n) 2).height v = if v = 3 then 1 else 0 := by
  let b := v-4
  let j := min v 4
  have eq : shifted strong ⟨1,2,4⟩ b j = v := by
    change (if j < 4 then j else j+b*1) = v
    simp only [j,b,Nat.mul_one];split <;> omega
  have h (i : ℕ) (g : 1 ≤ i) : (graph (row n) i).height v = (graph strong i).height j := by
    have a := same_score (i:=i) bad le_rfl (show j < last strong by change j < 5;unfold j;omega)
      (show shifted strong ⟨1,2,4⟩ b j < length (expand strong n) by rwa [eq])
    rw [eq,lifted,Blocks.raised_above _ g] at a
    change score (graph (row n) i) v v = score (graph strong i) j j at a
    simpa only [score_diag,Nat.add_right_cancel_iff] using a
  rw [h 1 le_rfl,h 2 (by decide)]
  rw [show min (v-1) 2 = min (j-1) 2 by unfold j;omega,show (if v = 3 then 1 else 0) = (if j = 3 then 1 else 0) by unfold j;split <;> split <;> omega]
  have a : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by unfold j;omega
  rcases a with a|a|a|a|a <;> rw [a] <;> decide +kernel

theorem layers_le {i r v p : ℕ} (l : v < length strong) (a : Edge strong i r v p) : i ≤ 2 := by
  by_contra! hi
  have h : (layers (base strong) 3).row.value v = 1 := by
    change v < 6 at l
    rcases (show v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have m := layers_value_antitone (base strong) (show 3 ≤ i from hi) v
  have u := (layers (base strong) i).positive v
  have z := (layers (base strong) i).row.parent_none_of_one
    (show (layers (base strong) i).row.value v = 1 by omega)
  have := ((graph strong i).parent_none_iff 0 v).mp z
  have := (graph strong i).parent_source a
  omega

theorem levels {i r v p n : ℕ} (l : v < length (row n)) (a : Edge (row n) i r v p) : i ≤ 2 := by
  obtain ⟨u,b,j,q,h,e,_⟩ := trace bad l a
  apply layers_le _ e
  change u < 5 ∧ _ ∨ u = 5 ∧ _ at h
  change u < 6;omega
end R5ZSelfPeak
