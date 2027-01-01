import R5ZChainShift
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

variable {d : ℕ}

theorem quiet_at (d n : ℕ) : Quiet (tilesAt d (n+1)) 5 3 := by
  intro h i j u l y b
  have q := R5Series.first_link (last_peak d) y l b u
  obtain ⟨e,r⟩ := ((last_peak d).right_iff u).mp q
  rcases (show i = 5 ∨ i = 6 ∨ i = 7 by omega) with rfl|rfl|rfl
  · exact (narrow (loc e) r.le).resolve_right r.ne
  · change col (T d) 8 h 6 at e;rw [eighth,clip_old (by decide : 6 < 7)] at e
    exact seventh_tail.mp e.1
  exact le_antisymm (no_eight e) (minG e)

theorem adjacent (d n i : ℕ) (l : 5 ≤ i) (v : i+1 < (tilesAt d n).n) :
    tilesAt d n G i (i+1) := by
  induction n generalizing i with
  | zero =>
    rw [tilesAt,R5Series.term_n,border] at v
    apply (R5Series.term_pre (last_peak d) _ (by omega : i+1 < 8)).mpr
    rcases (show i = 5 ∨ i = 6 by omega) with rfl|rfl
    · exact G6 d
    exact G7 d
  | succ n ih =>
    rcases lt_or_ge i 8 with z|z
    · rcases (Nat.le_of_lt_succ z).eq_or_lt with rfl|a
      · have g : (last_peak d).down G 7 8 := by
          rw [(last_peak d).right_iff (by decide : 5 ≤ 7)]
          refine ⟨?_,GL⟩
          change col (T d) 8 _ _;rw [eighth,clip_at];exact ⟨dest (G7 d),le_rfl⟩
        exact take_bit.mpr ⟨(v.trans_eq (R5Series.term_n _ _)),
          ((R5Series.tiles _ _).start (by decide : 8 < 9)).mpr g⟩
      rw [tilesAt,R5Series.term_n,border,Nat.succ_mul] at v
      have p := ih i l (by rw [tilesAt,R5Series.term_n,border];omega)
      have c : i+1 < 8 := by omega
      exact (R5Series.term_pre (last_peak d) (n+1) c).mpr ((R5Series.term_pre (last_peak d) n c).mp p)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ i)
    have b : t+1 < (tilesAt d n).n := by
      rw [tilesAt,R5Series.term_n,border,Nat.succ_mul] at v
      rw [tilesAt,R5Series.term_n,border];omega
    have p := (R5Series.periodic (last_peak d) n).carry b (ih t (by omega) b)
    rw [push_right (by omega : 5 ≤ t),push_right (by omega : 5 ≤ t+1),
      show t+(8-5) = 3+t by omega,show t+1+(8-5) = 3+t+1 by omega] at p
    exact p

theorem period (w : Law (tilesAt d (n+1)) W (tilesAt d (n+1)).n)
    (l : 5 ≤ i) (v : i < (tilesAt d n).n) : W (G,i+3) = W (G,i) := by
  have b : (tilesAt d n).n ≤ (tilesAt d (n+1)).n := by
    rw [tilesAt,tilesAt,R5Series.term_n,R5Series.term_n,border,border,Nat.succ_mul];omega
  have e : Same (tilesAt d n) (tilesAt d (n+1)) (tilesAt d n).n := by
    rw [tilesAt,R5Series.term_n,← R5Series.term_head (last_peak d) n];exact take_same _ _
  have z : i+3 < (tilesAt d (n+1)).n := by
    rw [tilesAt,R5Series.term_n,border] at v
    rw [tilesAt,R5Series.term_n,border,Nat.succ_mul];omega
  have a := (quiet_at d n).invariant (by decide) (R5Series.periodic (last_peak d) n)
    (w.same e b) w v (by rw [push_right l];exact z) (le_refl G)
  rw [push_right l] at a;exact a
end
end R5ZChain
