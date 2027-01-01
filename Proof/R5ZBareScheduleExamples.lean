import R5ZBareSchedule
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZBareSchedule.Examples
open R5ZBareClock Ordinal
open R5ZHZYBare (A)
open R5TriProbe (R)
attribute [local instance] wo

theorem online (g : domain) (m : ℕ) (p : typein lt g < clock m) :
    Nonempty (Insert g (m+2)) := insertions p

theorem any_history (g : domain) :
    (∃ m, Nonempty (Insert g m)) ↔ R (out g) < Y := exact_history g

theorem physical_sample (n : ℕ) : ∃ x, Physical x ∧ R x < R (A (n+1)) ∧ Fits x (n+5) ∧
    ∀ m, Fits x m → n < 2*m+5 := by
  obtain ⟨x,e,h,_,p,d⟩ := witness n
  exact ⟨x,physical.mpr (e.trans_lt (full_lower n)),h,p,d⟩

theorem transfer (n m k : ℕ) (h : Local n m k) :
    Pass n (m+3) ∧ n < 2*m+3 := ⟨h.pass,local_expense h⟩

theorem arbitrary_depth (n m k : ℕ) (h : Pass n m) :
    Local n (m+1) k := local_of_pass h k

theorem true_towers (n m : ℕ) (h : ∀ j, ∃ k ≥ j, Fits (floorAt n k) m) :
    Pass n (m+4) := tower_pass h

theorem exact_gate (n : ℕ) : (∃ m, Pass n m) ↔ R (A (n+1)) < Y := exact_pass n

theorem local_criterion : Reuse ↔ R (R5ZFullPairRank.dst 0 false) = Y := reuse_iff

theorem exact_global : R (R5ZFullPairRank.dst 0 false) = Y ↔ ∀ n, ∃ m, Pass n m := all_pass
end R5ZBareSchedule.Examples
