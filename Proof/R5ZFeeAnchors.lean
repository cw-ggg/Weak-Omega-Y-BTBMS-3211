import R5ZFeePublishedLow
/-! 相对头在 1,2 后从 4 开始。只用原生表的最初两个最高要求辨认公用门。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {H h g b : Addr} {x q d j v m r n : ℕ}

def secondRow : Addr := .tip .sky 1 0
def publicRow : Addr := .tip .sky 2 0

structure Anchors (A : Table) : Prop where
  first : SlotMax A 1 0 ground
  second : SlotMax A 2 1 secondRow

theorem first_lt : ground < secondRow := Addr.tip_left _ (Nat.zero_lt_succ 0) _ _
theorem public_lt : secondRow < publicRow := Addr.tip_left _ (Nat.lt_succ_self 1) _ _
theorem second_valid : secondRow.Valid := ⟨trivial,Nat.zero_le _,trivial⟩
theorem second_fixed (u : 2 ≤ q) : secondRow.map (push q d) = secondRow := by
  rw [secondRow,Addr.map_tip,push_left (show 1 < q from u)];rfl

theorem edge_limit (o : A.Ordered) (s : SlotMax A (m+1) m g) (v : A h m x) : h ≤ g := by
  rcases (show m+1 ≤ x from Table.lt v).eq_or_lt with e|e
  · exact s.high (show A h m (m+1) by rwa [e])
  apply s.high
  by_contra b
  obtain ⟨i,k,t,y,_⟩ := o e (Nat.lt_succ_self _) v b
  omega

namespace Anchors
variable (s : Anchors A) (o : A.Ordered)
include s o

theorem early (v : A h m x) (k : m < 2) : h = ground ∨ h = secondRow := by
  rcases Nat.lt_succ_iff.mp k |>.eq_or_lt with rfl|e
  · have b := edge_limit o s.second v
    rcases (Table.loc v).atCol with a|⟨P,n,rfl,u⟩
    · have y := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (Table.lt a))
      rw [y] at a
      exact .inl (le_antisymm (s.first.high a) (ground_le (Table.valid v)))
    rcases u with rfl|u
    · exact .inr (le_antisymm b ((Nat.eq_zero_or_pos n).elim (fun z => by subst n;exact le_rfl)
        (fun t => (Addr.tip_right _ _ t).le)))
    have y := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (Table.lt u))
    have z := (Addr.permits_iff (Table.pos u)).mp (Table.valid v).2.2
    rw [y] at u
    have eq := le_antisymm (s.first.high u) (ground_le (Table.valid u))
    rw [eq] at z;exact (Nat.not_lt_zero _ z).elim
  have y := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp e)
  subst m;exact .inl (le_antisymm (edge_limit o s.first v) (ground_le (Table.valid v)))

theorem low (v : A h m x) (k : h ≤ secondRow) : h = ground ∨ h = secondRow := by
  induction h generalizing m x with
  | sky => exact (Table.pos v rfl).elim
  | tip P i n ih =>
    have u : A (P.tip i n) i x := Table.root v
    rcases lt_or_ge i 2 with t|t
    · exact s.early o u t
    have y : P ≠ .sky := by
      rintro rfl;exact (Addr.tip_left .sky (show 1 < i from t) 0 n).not_ge k
    have a := (Table.loc u).prefix.resolve_left y
    have w : P ≤ secondRow := le_of_not_gt (fun b => k.not_gt (Addr.lt_tip second_valid t b n))
    have z := (Addr.permits_iff y).mp (Table.valid v).2.2
    rcases ih a w with rfl|rfl <;> exact (Nat.not_lt_zero _ z).elim

theorem positive (v : A h m x) (t : 0 < h.deg) : secondRow < h ∧ 2 ≤ m := by
  constructor
  · by_contra! y;rcases s.low o v y with rfl|rfl <;> exact (Nat.lt_irrefl _ t).elim
  by_contra! y;rcases s.early o v y with rfl|rfl <;> exact (Nat.lt_irrefl _ t).elim

theorem gap (v : A H m r) (t : 0 < H.deg) : secondRow < H.tip r 0 := by
  obtain ⟨k,y⟩ := s.positive o v t
  exact Addr.lt_tip second_valid (y.trans (Table.lt v).le) k _

theorem group (v : A h m x) (t : 0 < h.deg) : secondRow < Fee.low h m := by
  obtain ⟨_,y⟩ := s.positive o v t
  obtain ⟨a,_,b,_⟩ := owner_low v t
  by_contra! k
  rcases s.low o a k with e|e <;> rw [e] at b <;> simp [ground,secondRow] at b <;> omega
end Anchors
end
end R5Z.Fee
