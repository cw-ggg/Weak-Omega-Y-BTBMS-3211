import R5SeriesLift

/-! 经两次第零根复制后暴露局部双层入口。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.PTO (child b rho)
open R5PointWeak (y)
open R5PointWeak.Seam (entry)
noncomputable section
variable {A : Table} {K n i j d e x a : ℕ} {h : Addr}

theorem Attached.take (u : Attached A d e) (n : ℕ) : Attached (A.take n) d e := by
  intro h i j s t y w
  rw [take_n] at w
  rw [take_bit,and_iff_right (lt_min_iff.mp w).1]
  exact u s t y (lt_min_iff.mp w).2

theorem Attached.next (u : Attached A d e) (p : Peak A x h a) (l : e ≤ a) (n : ℕ) :
    Attached (term p n) d e := by
  intro g i j s t y w
  obtain ⟨r,m,z,v⟩ := inherited p l y (w.trans_eq (term_n p n))
  exact (v t).trans (u s t m (z.trans p.bound))

abbrev beginAt (K : ℕ) := board (entry K)

theorem begin_eq (l : 1 ≤ K) : beginAt K = (term (py K l) 2).take 5 := by
  rw [← native _ (y_size K)]
  change code (OmegaY.Expansion.Dynamics.next (child (y K) 2).val 0) = _
  rw [zero_code,len,R5PointWeak.Seam.second l];rfl

theorem begin_n (l : 1 ≤ K) : (beginAt K).n = 5 := by rw [begin_eq l,take_n,term_n];decide

theorem begin4 (l : 1 ≤ K) : (beginAt K).take 4 = term (py K l) 1 := by
  rw [begin_eq l,take_take _ (by decide)];exact term_head (py K l) 1

theorem begin2 (l : 1 ≤ K) : (beginAt K).take 2 = base K := by
  rw [begin_eq l,take_take _ (by decide),y_head l]

theorem begin_peak (l : 1 ≤ K) : (beginAt K).Peak 4 (bare 2 0) 2 := by
  have q : (output (py K l) 2).Peak 4 (bare 2 0) 2 :=
    ((tiles _ 2).block 1 (by decide)).peak (Single.push (by decide) _) (py_down l)
  rw [begin_eq l]
  apply q.transport
  simp [term,border]

theorem begin_low (l : 1 ≤ K) : Cross (beginAt K) 2 1 := by
  rw [begin_eq l];exact (y_low l 2).take _

theorem begin_link (l : 1 ≤ K) : beginAt K G 0 2 := by
  rw [begin_eq l]
  exact ((y_attached l 2).take 5 (Nat.zero_le _) (by decide : 0 < 2) le_rfl
    (by rw [take_n,term_n];decide)).mpr ⟨rfl,rfl⟩

theorem begin_chain (l : 1 ≤ K) : Linked (beginAt K) 2 4 := by
  intro i y u
  obtain rfl : i = 3 := by omega
  have v : beginAt K (bare 2 K) 2 3 := by
    have z := (y_high l).bit
    rw [← begin4 l] at z
    exact (take_bit.mp z).2
  exact lower v (Loc.of_bit (begin_link l)) (minG v)

theorem low_or_own (c : Cross A d 1) (v : A h d j) : (∃ k, h = bare d k) ∨ h = G := by
  rcases (loc v).atCol with y|⟨P,u,rfl,z⟩
  · exact .inr (c (lt y) le_rfl y).1
  rcases z with rfl|z
  · exact .inl ⟨_,rfl⟩
  have eq := (c (lt z) le_rfl z).1
  have s := (valid v).2.2
  rw [eq] at s
  exact (Nat.not_lt_zero _ s).elim

theorem begin_seam (l : 1 ≤ K) (s : 2 ≤ i) :
    (begin_peak l).down h i 4 ↔ h = G ∧ i = 2 := by
  have p := begin_peak l
  constructor
  · intro t
    obtain ⟨z,h0⟩ := (p.right_iff s).mp t
    have r : i ≤ 2 := by
      apply le_of_not_gt
      intro v
      obtain rfl : i = 3 := by have := lt z; omega
      have eq : (output (py K l) 2) h 3 4 := by
        rw [begin_eq l] at z; exact (take_bit.mp (take_bit.mp z).2).2
      have b := (tiles (py K l) 2).block 1 (by decide)
      obtain ⟨_,g,u,_⟩ := b.back (Nat.lt_succ_self 2) (Nat.lt_succ_self 1)
        (.last b.strict 1) eq
      exact Nat.one_ne_zero ((py_bits l).mp u).2
    obtain rfl := le_antisymm r s
    rcases low_or_own (begin_low l) z with ⟨k,rfl⟩|e
    · exact ((bare_mono _).monotone (Nat.zero_le k) |>.not_gt h0).elim
    exact ⟨e,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact p.edge_iff.mpr ⟨Loc.of_bit (begin_link l),Addr.tip_left _ (by decide : 0 < 2) _ _⟩

end
end R5Series
