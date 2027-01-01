import R5ZFeeLaunch
/-! 对一个真实档位给出上取后首件的两个界。比较纯费时允许其后仍有早父。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Z.Fee
open OY OY.Projection
open OmegaY.Normalization.Scale Table
open Failure
noncomputable section
open Classical
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {g H : Addr}
  {m q r d n i : ℕ} {K J : α} {R : Receipts α} {D : List (Slot α)}

theorem visible (h : J < K) (t m : ℕ) (D : List (Slot α)) :
    cutTail K (mark m (lowFee t J)::D) = mark m (lowFee t J) :: cutTail K D := by
  have f : ¬ hit K (lowFee t J) := h.not_ge
  simp [cutTail,bill,mark,up,f]

def Tier (m n : ℕ) (D : List (Slot α)) := ∃ a T, D = mark m a::T ∧ a ≤ pureFee n ∧
  (∀ i, i < n → pureFee i < a)

theorem pure_tier (m n : ℕ) (D : List (Slot α)) : Tier m n (mark m (pureFee n) :: D) :=
  ⟨_,_,rfl,le_rfl,fun _ l => Prod.Lex.lt_iff.mpr (.inl l)⟩

theorem tier_rise {T : List (Slot α)} (a : Tier m i D) (b : Tier m n T) (e : i < n) : D < T := by
  obtain ⟨_,_,rfl,h,_⟩ := a
  obtain ⟨_,_,rfl,_,k⟩ := b
  exact List.Lex.rel (mark_strict m (h.trans_lt (k _ e)))

namespace Receipts.Register
variable (s : R.Register A r H) (p : LastPaid A r m H) (b : Band A H r g)
include s p b

theorem ended_le (e : LastPaid A (r+1) r g) (k : ⊥ < K) (l : K ≤ R.name r) :
    R.read r m H K ≤ [mark m (pureFee g.deg)] := by
  rw [s.ended p b e k l]
  split
  · exact le_rfl
  next z =>
    have a := Nat.pos_of_ne_zero (not_or.mp z).1
    rcases lt_or_ge (R.packet (r+1)) K with y|y
    · rw [visible y]; exact le_of_lt (List.Lex.rel (mark_strict m (private_lt a _)))
    rw [low_cut y a]

theorem tier (nz : ∀ i, ⊥ < R.packet i) (k : ⊥ < K) (l : K ≤ R.name r) :
    Tier m g.deg (R.read r m H K) := by
  have complete (e : LastPaid A (r+1) r g) : Tier m g.deg (R.read r m H K) := by
    rw [s.ended p b e k l]
    split
    · exact pure_tier _ _ _
    next z =>
      have a := Nat.pos_of_ne_zero (not_or.mp z).1
      rcases lt_or_ge (R.packet (r+1)) K with y|y
      · rw [visible y]
        refine ⟨_,_,rfl,(private_lt a _).le,fun i w => ?_⟩
        exact lt_of_le_of_lt (pure_le (show i ≤ g.deg-1 by omega))
          (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,nz _⟩))
      rw [low_cut y a]; exact pure_tier _ _ _
  cases b with
  | top h => exact complete (top_end p h)
  | mid u y z =>
    obtain ⟨X,t⟩ := OY.trace_exists (A.fits (r+1)) (H ≤ ·) (r+1)
    by_cases e : X = []
    · subst X;exact complete (no_out p u y z t)
    rw [s.turned p (.mid u y z) z t e k l]
    exact pure_tier _ _ _

end Receipts.Register

/-- 私价必须同时未饱和且严格早于本次所用的名界。 -/
def Unfilled (R : Receipts α) (r : ℕ) (K : α) := ¬ R.plus (r+1) ∧ R.packet (r+1) < K

namespace Receipts.Register
variable (s : R.Register A r H) (p : LastPaid A r m H) (b : Band A H r g)
include s p b

theorem close (e : LastPaid A (r+1) r g) (k : ⊥ < K) (l : K ≤ R.name r)
    (z : g.deg = 0 ∨ ¬ Unfilled R r K) : R.read r m H K = [mark m (pureFee g.deg)] := by
  rw [s.ended p b e k l]
  split
  · rfl
  next h =>
    obtain ⟨a,u⟩ := not_or.mp h
    exact low_cut (le_of_not_gt fun t => (z.resolve_left a) ⟨u,t⟩) (Nat.pos_of_ne_zero a) m _

theorem opened (e : LastPaid A (r+1) r g) (k : ⊥ < K) (l : K ≤ R.name r)
    (t : 0 < g.deg) (z : Unfilled R r K) :
    R.read r m H K = mark m (lowFee (g.deg-1) (R.packet (r+1))) :: cutTail K (R.atRow r H).later := by
  rw [s.ended p b e k l,if_neg (not_or.mpr ⟨t.ne',z.1⟩),visible z.2]

end Receipts.Register
end
end R5Z.Fee
