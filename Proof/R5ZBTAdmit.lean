import R5ZBTAdmitCriterion
import R5ZBTAdmitImage
set_option maxHeartbeats 1600000
namespace R5ZBTAdmit
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZPaste
open R5WReselectReview (Cut)
variable {A B d E : Forest} {a c o : ColAddr} {x y : Cut} {i j k n p q : ℕ} {u : Column}

open R5ZBTZone
variable {a : Cut}

/-- 整片条件成立时，真实最小许可的严格截词和可计算支撑截词相等的精确边界。 -/
theorem strict_exact (v : ZoneData d) (h : Least d a) :
    strictSupport d = above d (letters a.val.val) ↔ Native (support d) := by
  constructor
  · intro k
    rcases v.split with n|⟨z,_⟩
    · exact n
    exact ⟨a,(min_empty v.1 h (k.symm.trans z)).1⟩
  intro n;rw [strictSupport,(eq_minimum v.1 h).mp n];rfl

theorem read_exact (v : ZoneData d) (h : Least d a) :
    readSupport d = above d (letters a.val.val) ↔ Native (support d) := by
  rw [← read_support v.1 v.2.1 v.2.2.1 v.2.2.2,strict_exact v h]

theorem singleton_exact (v : ZoneData d) :
    (Image [d] ↔ LeafTest Occurs [d]) ↔ Native (support d) := by
  have w : ∀ b ∈ [d], ZoneData b := by simpa using v
  have t : Desc [d] := by simp [Desc]
  rw [leaf_image w,and_iff_right t]
  constructor
  · intro k
    rcases v.split with n|⟨z,_⟩
    · exact n
    apply And.left (b:=LeafTest Occurs [d])
    apply k.mpr
    apply (leaf_test t (fun b m => by
      obtain rfl := List.mem_singleton.mp m
      exact leaf_formula v.1 v.2.1 v.2.2.1 v.2.2.2)).mp
    intro u b y e
    have m : b ∈ [d] := by rw [e];simp
    obtain rfl := List.mem_singleton.mp m
    rw [z];exact le_of_not_gt (List.not_lt_nil _)
  exact fun n => and_iff_right n
end R5ZBTAdmit
