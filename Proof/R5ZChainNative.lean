import R5ZChainReturn
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

variable {d k : ℕ}

theorem no_two (b : T d h 1 2) : h ≤ bare 0 (d+1) := by
  change col (T d) 2 _ _ at b;rw [second,clip_at] at b;exact b.2

theorem no_three (b : T d h 2 3) : h ≤ G := by
  change col (T d) 3 _ _ at b;rw [third,clip_at] at b;exact b.2

theorem no_six (b : T d h 5 6) : h ≤ hi d := by
  change col (T d) 6 _ _ at b;rw [sixth,clip_at] at b;exact b.2

theorem no_eight (b : T d h 7 8) : h ≤ G := by
  change col (T d) 8 _ _ at b;rw [eighth,clip_at] at b;exact b.2

theorem wide (v : Over (T d) r k j) : r+k < 8 ∧ j+k < 9 := by
  have := v.start;have b := v.bound_end;rw [T,code_n] at b;change j+k < 9 at b;omega

theorem returns_zero (v : Over (T d) 0 k j) : False := by
  have a := required v (first d).edge le_rfl v.start
  change T d (bare (0+k) (d+1)) (0+k) (0+k+1) at a
  rw [Nat.zero_add] at a
  have := wide v;have := v.width
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Addr.tip_left _ (by decide : 0 < 1) _ _).not_ge (no_two a)
  · exact (Addr.tip_left _ (by decide : 0 < 2) _ _).not_ge (no_three a)
  · exact (by decide : 3 ≠ 0) (mid d a).2
  · exact central v
  · exact (Addr.tip_left _ (by decide : 4 < 5) _ _).not_ge (no_six a)
  · exact (Addr.tip_left _ (by decide : 0 < 6) 0 (d+1)).ne' (seventh_tail.mp a)
  exact (Addr.tip_left _ (by decide : 0 < 7) _ _).not_ge (no_eight a)

theorem returns_inner (v : Over (T d) r k j) (b : 0 < r) (l : r < 4) : False := by
  have u : r+k < 4 := lt_of_not_ge (fun t => before v t b l)
  have := v.width
  rcases (show r = 1 ∧ k = 1 ∨ r = 1 ∧ k = 2 ∨ r = 2 ∧ k = 1 by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have a : T d (bare 0 (d+1)) 2 3 := required v (second_edge d) le_rfl v.start
    exact (bare_mono 0 (Nat.succ_pos d)).not_ge (no_three a)
  · have a : T d (bare 0 (d+1)) 3 4 := required v (second_edge d) le_rfl v.start
    exact (by decide : 3 ≠ 0) (mid d a).2
  have a : T d G 3 4 := required v (third_edge d) le_rfl v.start
  exact (by decide : 3 ≠ 0) (mid d a).2

theorem returns_outer (v : Over (T d) r k j) (b : 4 ≤ r) : False := by
  have := wide v;have := v.width;have := v.start
  rcases (show r = 4 ∨ r = 5 ∨ r = 6 by omega) with rfl|rfl|rfl
  · have a := required v (fifth d).edge le_rfl v.start
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl
    · exact (Addr.tip_left .sky (by decide : 4 < 5) (d+1) (d+1)).not_ge (no_six a)
    · exact (Addr.tip_left .sky (by decide : 0 < 6) 0 (d+1)).ne' (seventh_tail.mp a)
    exact (Addr.tip_left .sky (by decide : 0 < 7) 0 (d+1)).not_ge (no_eight a)
  · have a := required v (sixth_edge d) le_rfl v.start
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · exact (GL.trans (LH d)).ne' (seventh_tail.mp a)
    exact (GL.trans (LH d)).not_ge (no_eight a)
  obtain rfl : k = 1 := by omega
  obtain rfl : j = 7 := by omega
  exact finish_return v

theorem regular (d : ℕ) : (T d).Regular := by
  intro r k j v
  rcases Nat.eq_zero_or_pos r with rfl|t
  · exact returns_zero v
  rcases lt_or_ge r 4 with l|l
  · exact returns_inner v t l
  exact returns_outer v l

theorem generated (d : ℕ) : Generated (Z d) := (return_iff _).mp (regular d)

def native (d : ℕ) : GeneratedExpr := ⟨Z d,generated d⟩
end
end R5ZChain
