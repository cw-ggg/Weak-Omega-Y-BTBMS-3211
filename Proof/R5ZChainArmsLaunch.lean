import R5ZChainArmsInitial

/-! 可在第三次复制之后任意指定内行价。此前的内行计数取对应有限各份的最大。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY
open R5ZChain.HZY.Zero (Aligned)
open R5PointAnchor (code child)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open WeakE (Segment)
variable {A : Table} {i j a x k n m r : ℕ}

theorem collect (f : ℕ → Digits) (n : ℕ) : ∃ d : Digits, ∀ k ≤ n, (f k).val ≤ d.val := by
  induction n with
  | zero => exact ⟨f 0,fun k e => by rw [Nat.eq_zero_of_le_zero e]⟩
  | succ n ih =>
    obtain ⟨d,h⟩ := ih
    rcases le_total d.val (f (n+1)).val with b|b
    · refine ⟨f (n+1),fun k e => ?_⟩
      rcases e.eq_or_lt with rfl|e
      · exact le_rfl
      exact (h k (Nat.le_of_lt_succ e)).trans b
    refine ⟨d,fun k e => ?_⟩
    rcases e.eq_or_lt with rfl|e
    · exact b
    exact h k (Nat.le_of_lt_succ e)

theorem high_free (q : A.Peak x (bare r 1) a) (n : ℕ) (s : Count) : ∃ p, Nested q n p s := by
  let d := fun u i j => collect (fun k => destCount s x a k u i j) n
  refine ⟨fun u i j => (d u i j).choose,?_,?_,?_⟩
  · intro u i j k l _ _ _ _ _ _ _;exact (d u i j).choose_spec k l
  · intro u i k l _ _ _ _
    exact ⟨fun _ _ _ _ e => (by cases e),fun _ _ _ => (d u i x).choose_spec k l.le⟩
  intro _ _ _ _ _ _ _ _ _ _ e;cases e

theorem launch (n m : ℕ) : ∃ X z, Actual X z (size n m) ∧ R z < R (child C 4) ∧
    Aligned (board (point n m)) (code z) ∧ (∀ p, Models X (bills (board (point n m)) (fees p))) ∧
    ∀ k s, ∃ (Y : Segment) (t : Cut), ∃ δ, Y.val = code t ∧
      Aligned (board (third n m (k+1))) (code t) ∧ R t < R z ∧
      Response X Y (size n m) 2 (k+1) δ ∧ Models Y (bills (board (third n m (k+1))) (fees s)) := by
  have l : 3 ≤ size n m := by unfold size;omega
  have y : locX n m-2 = size n m := by unfold locX size;omega
  obtain ⟨X,z,d,b⟩ := any_width l
  have h (p : Count) : Models X (bills (board (point n m)) (fees p)) := by
    intro _ _ _ e
    exact initial_graph d.chain (initial_bills (complete_start n m p) (by rw [width];omega) e)
  refine ⟨X,z,d,b,?_,h,?_⟩
  · rw [Zero.Aligned,Zero.Frame,← d.same,d.chain.1,width];exact ⟨⟨by omega,by omega,d.pre⟩,by omega⟩
  intro k s
  obtain ⟨p,v⟩ := high_free (third_peak n m) (k+1) s
  obtain ⟨δ,u⟩ := v.step (layer_point n m) le_rfl
  obtain ⟨Y,e⟩ := respond u.budget d.chain.2.1 (by rw [y];exact d.chain.1)
    (h p (lower_bill le_rfl (peak_edge (third_peak n m)))) (Nat.succ_pos k)
  obtain ⟨t,f,j⟩ := Height.written d.same.symm e.path
  refine ⟨Y,t,δ,f.symm,?_,j,by rwa [y] at e,?_⟩
  · rw [f,Zero.Aligned,Zero.Frame,e.size,third_size,y]
    simp only [Nat.succ_eq_add_one,show 4-2=(2:ℕ) from rfl]
    exact ⟨⟨by omega,by omega,old_prefix e.keep (by omega) d.pre⟩,by omega⟩
  rw [native_third]
  exact fun ⦃_ _ _⦄ g => models_next (h p) e (bills_step u (rated (layer_point n m) p) le_rfl g)
end R5ZChainArms
