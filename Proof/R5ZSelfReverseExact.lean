import R5ZSelfReverseOrder
/-! 验史序中相同物理词按自然数打破平局，整个前缀区间的序型不变。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5ZSelfReverse
open Ordinal
open R5TriProbe (R)
open R5ZFullPairRank.Height (relation)
open R5ZSelfWindow (line one)
noncomputable section
variable {n : ℕ}

def bill (i : Ticket n) : Ordinal.{0} := ω * R (pick i) + (i.val : Ordinal.{0})

theorem paid {i j : Ticket n} (l : relation (screen n).order i j) : bill i < bill j := by
  rw [earlier_iff] at l
  rw [bill,bill]
  rcases l with l|⟨e,l⟩
  · apply lt_of_lt_of_le (add_lt_add_right (natCast_lt_omega0 _) _)
    rw [←Ordinal.mul_succ]
    exact (mul_le_mul_right (Order.succ_le_of_lt l) _).trans (self_le_add_right _ _)
  rw [e];exact add_lt_add_right (Nat.cast_lt.mpr l) _

theorem ceiling (i : Ticket n) : bill i < R (gate n) := by
  have a := isPrincipal_add_omega0_opow (R (gate n))
  have m := isPrincipal_mul_omega0_opow_opow (R (gate n))
  rw [fixed] at a
  rw [fixed,fixed] at m
  have e : 1 < R (gate n) := R5Z.Letter.above_one (fixed n)
  have g : ω < R (gate n) := by
    have v := (isNormal_opow one_lt_omega0).strictMono e
    rw [opow_one,fixed] at v;exact v
  exact a (m g (interval.mp (seen i)).2) ((natCast_lt_omega0 i.val).trans g)

theorem exact_order (n : ℕ) : (screen n).order.otp = R (gate n) := by
  let L := relation (screen n).order
  letI : IsWellOrder (Ticket n) L := (screen n).order.wo
  have bound (i : Ticket n) : typein L i ≤ bill i := by
    induction i using (IsWellFounded.wf (r:=L)).induction with
    | h i ih =>
      apply le_of_forall_lt
      intro o p
      obtain ⟨j,rfl⟩ := typein_surj L (p.trans (typein_lt_type L i))
      have s := (typein_lt_typein L).mp p
      exact (ih j s).trans_lt (paid s)
  apply le_antisymm _ (left n)
  apply le_of_forall_lt
  intro o p
  obtain ⟨i,rfl⟩ := typein_surj L p
  exact (bound i).trans_lt (ceiling i)
end
end R5ZSelfReverse
