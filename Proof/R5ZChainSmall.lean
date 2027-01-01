import R5ZChainConnect
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

namespace Small
open OneY.Normalization (push)
variable {k : ℕ}

/-- 复制对应位置的紧邻输入，要么带高行，要么前一点有入边。 -/
def Pattern (A : Table) (x : ℕ) :=
  ∀ i, i < x → (∃ h, A h i (i+1) ∧ G < h) ∨
    (∃ h, 0 < i ∧ A h (i-1) i ∧ (i = 2 ∨ i = 3 ∨ 6 ≤ i))

theorem pattern (p : Same A (cover 0 n) (8+n*3+2)) : Pattern A (8+n*3+1) := by
  have e : Same A (T 0) 8 := ((p.restrict (by omega)).trans (cover_prefix 0 n)).restrict
    (by omega) |>.trans (R5Series.term_pre _ _)
  intro i l
  rcases lt_or_ge i 6 with b|b
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl ⟨_,(e (by decide : 1 < 8)).mpr (first 0).edge,bare_mono 0 (by decide : 0 < 1)⟩
    · exact .inl ⟨_,(e (by decide : 2 < 8)).mpr (second_edge 0),bare_mono 0 (by decide : 0 < 1)⟩
    · exact .inr ⟨_,by decide,(e (by decide : 2 < 8)).mpr (second_edge 0),by decide⟩
    · exact .inr ⟨_,by decide,(e (by decide : 3 < 8)).mpr (third_edge 0),by decide⟩
    · exact .inl ⟨_,(e (by decide : 5 < 8)).mpr (fifth 0).edge,GL.trans (LH _)⟩
    exact .inl ⟨_,(e (by decide : 6 < 8)).mpr (sixth_edge 0),GL.trans (LH _)⟩
  obtain ⟨h,t⟩ := cover_adjacent 0 n (i-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at t
  exact .inr ⟨_,by omega,(p (by omega : i < 8+n*3+2)).mpr t,.inr (.inr b)⟩

theorem no_prior (b : Pattern A m) (xlow : ∀ h, A h x (x+1) → h ≤ G)
    (none : ∀ i, i ≤ m → (i = 2 ∨ i = 3 ∨ 6 ≤ i) → ∀ h, ¬ A h (i-1) x)
    (v : Over A r k j) (u : r+k ≤ x) (w : x < j+k) (l : x-k < m) (old : x = m ∧ 6 ≤ x ∨ r+k = x) : False := by
  have c := v.width
  let i := x-k
  have a : r ≤ i := by unfold i;omega
  have t : i < j := by unfold i;omega
  have e : i+k = x := by unfold i;omega
  rcases b i l with ⟨h,p,f⟩|⟨h,y,p,f⟩
  · have s := required v p a t;rw [e] at s
    have q : G ≤ G.map (push r k) := by
      change G ≤ bare (push r k 0) 0
      rcases Nat.eq_zero_or_pos (push r k 0) with e|e
      · rw [e]
      exact (Addr.tip_left _ e _ _).le
    exact (q.trans_lt ((shiftMono r k) f)).not_ge (xlow _ s)
  have z := v.prior.carry t p
  rw [push_right a,e] at z
  rcases a.eq_or_lt with eq|b'
  · rw [push_left (by omega : i-1 < r)] at z
    exact none i (le_of_lt l) f _ z
  rw [push_right (by omega : r ≤ i-1)] at z
  have q : i-1+k = x-1 := by omega
  rw [q] at z
  obtain ⟨rfl,large⟩ := old.resolve_right (by omega)
  exact none _ le_rfl (.inr (.inr large)) _ z
end Small
end
end R5ZChain
