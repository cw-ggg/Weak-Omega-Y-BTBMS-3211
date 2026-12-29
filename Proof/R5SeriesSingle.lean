import R5SeriesRise

/-! 单裸头对应末尾 2，两个母项的全体孩子同下标等秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series.Single
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open OmegaY.PTO (rho b child)
open R5PointWeak (y)
open R5TriProbe (R node)
open R5PointAnchor (code)
open Ordinal
open scoped Ordinal
noncomputable section
variable {K : ℕ}

def W (K : ℕ) := child (child (y (K+2)) 1) 0

theorem W_val (K : ℕ) : (W K).val.val = [1,K+4,2] := by
  change (next (child (y (K+2)) 1).val 0).val = _
  rw [next_zero,R5PointWeak.Seam.first (by omega : 1 ≤ K+2)];rfl

theorem W_eq (K : ℕ) : board (W K) = (py (K+2) (by omega)).down := by
  obtain ⟨g,i,p,v⟩ := lower_code (s:=(y (K+2)).val) (t:=(W K).val)
    (front:=[1,K+4]) (last:=3) (R5PointWeak.y_values _) (by decide) (W_val K)
  obtain ⟨rfl,rfl⟩ := p.unique (py (K+2) (by omega))
  exact v.symm

theorem W_size (K : ℕ) : (board (W K)).n = 3 := by rw [W_eq];rfl

theorem W_peak (K : ℕ) : (board (W K)).Peak 2 G 0 := by
  rw [W_eq];exact py_down (by omega : 1 ≤ K+2)

theorem W_head (K : ℕ) : (board (W K)).take 2 = base (K+2) := by
  rw [W_eq]
  exact take_eq ((py (K+2) (by omega)).down_same.trans (y_pre _)) (by rw [Peak.down_n];decide) (base_size _)

def B (k : ℕ) := (R5PointAnchor.of_path (Ord.band_path k 0)).choose

theorem B_code (k : ℕ) : code (B k) = (code (node k)).snoc (R5PointAnchor.bare 1) := by
  rw [Ord.node_eq];exact (R5PointAnchor.of_path (Ord.band_path k 0)).choose_spec.1

theorem N_code (k : ℕ) : (code (node k)).columns = [.nil, Ord.slot k] := by
  rw [Ord.node_eq];rfl

theorem W_rank (K : ℕ) : rho (W K) = b (K+2)*ω := by
  rw [← core,wt_single (W_peak K) (W_size K) (cross_zero _ _),W_head]
  exact congrArg (· * ω) (core _)

theorem rank (K : ℕ) : rho (W K) = R (B (K+1)) := by
  rw [W_rank,R5PointAnchor.single_rank (B_code _) (N_code _),base_eq]

theorem W_ch (K n : ℕ) : rho (child (W K) n) = b (K+2)*(↑n+1) := by
  rw [← core,native _ (W_size K) (W_peak K),wt_repeat _ (cross_zero _ _),W_head]
  exact congrArg (· * ((n : Ordinal.{0})+1)) (core _)

theorem children (K n : ℕ) : rho (child (W K) n) = R (R5PointAnchor.child (B (K+1)) n) := by
  rw [W_ch,R5PointAnchor.repeated_rank (B_code _) (N_code _),base_eq]

theorem W_width (K n : ℕ) : (child (W K) n).val.val.length = 2+n*2 := by
  have h := congrArg Table.n (native _ (W_size K) (W_peak K) n)
  rw [board,code_n,term_n,border] at h;exact h

theorem W_pre (K n : ℕ) : ∃ t, (child (W K) (n+1)).val.val = [1,K+4,1] ++ t := by
  obtain ⟨p⟩ := OmegaY.Expansion.preparation_total [K+4] 2 (by simp) (by decide)
  have r := next_run (W K).val (n+1)
  rw [W_val] at r
  obtain ⟨u,e⟩ := p.decremented_prefix_of_expand (by decide) (Nat.succ_pos n) r
  exact ⟨u,e.symm⟩

end
end R5Series.Single
