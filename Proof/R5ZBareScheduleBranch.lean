import R5ZBareScheduleRoute
/-! 真实正支。允许略去任一有限深度的整个嵌套塔初段。
旧单根表证书也可直接在其原宽加二列使用。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZBareSchedule
open OneY.PairPTO R5ZBareClock Ordinal
open R5WReselectReview (Cut)
open R5PointAnchor (child)
open R5ZHZYBare (A Q)
noncomputable section
attribute [local instance] wo
variable {n m k : ℕ}
local notation "ρ" => R5TriProbe.R

theorem pay (h : ρ (A (n+1)) < clock m) : Pass n (m+2) := by
  rw [←cut_rank] at h
  exact exact_test.mp (insertions h)

theorem exact_pass (n : ℕ) : (∃ m, Pass n m) ↔ ρ (A (n+1)) < Y := by
  rw [←cut_rank,←exact_insert];exact exists_congr (fun _ => exact_test.symm)

/-- 忽略该真支展开 k+2 次复制所得点之前的全部森林。 -/
def floorAt (n k : ℕ) := child (A (n+1)) (k+2)

theorem floor_word (n k : ℕ) : (floorAt n k).val.val = R5ZHZYBare.tower n (k+2) :=
  R5ZHZYBare.expand_stack _ _

def Local (n m k : ℕ) := Launch (floorAt n k) (A (n+1)) (startAt m)

theorem exact_local (n m k) : Local n m k ↔ ρ (A (n+1)) ≤ clock m := by
  have live := R5ZHZYBare.live n
  refine ⟨fun t => Launch.force t (R5PointAnchor.smaller live.ne _) (branch_fixed n) (acc m),?_⟩
  intro h
  exact launch (acc m) h ((R5ZHZYBare.middle_lt n).trans_le
    ((R5PointAnchor.increasing live).monotone (by omega : 2 ≤ k+2)))

theorem Local.pass (h : Local n m k) : Pass n (m+3) :=
  pay (((exact_local _ _ _).mp h).trans_lt (strict (Nat.lt_succ_self _)))

theorem local_of_pass (h : Pass n m) (k : ℕ) : Local n (m+1) k :=
  (exact_local _ _ _).mpr (cost h).1

theorem local_change (h : Local n m k) (l : ℕ) : Local n m l :=
  (exact_local _ _ _).mpr ((exact_local _ _ _).mp h)

theorem local_expense (h : Local n m k) : n < 2*m+3 :=
  R5ZHZYBare.necessary (((exact_local _ _ _).mp h).trans (upper m).le)

theorem extend_insert {g : domain} (a : Insert g m) : Nonempty (Insert g (m+1)) := by
  let ok := fun (k w : ℕ) D p => ∃ z, w = z+1 ∧ a.ok k z D p
  obtain ⟨p,t⟩ := a.empty
  refine ⟨⟨ok,⟨p,m,rfl,t⟩,?_,?_,?_⟩⟩
  · rintro k w D f ⟨z,rfl,h⟩ i hi
    exact Nat.lt_succ_of_lt (a.slot h i hi)
  · rintro k w D f ⟨z,rfl,h⟩;exact a.pair h
  rintro k w D f ⟨z,rfl,h⟩ _
  obtain ⟨v,F,q,e,l,t,r⟩ := a.more h trivial
  exact ⟨v+1,F,q,e,l.appendLast,⟨v,rfl,t⟩,r⟩

theorem pass_larger (h : Pass n m) {v : ℕ} (l : m ≤ v) : Pass n v := by
  induction l with
  | refl => exact h
  | step _ ih =>
    obtain ⟨a⟩ := exact_test.mpr ih
    exact exact_test.mp (extend_insert a)

open R5ZBareReverse (Track Single slot)

theorem tracked {D : OneY.Normalization.Table} {z : Cut} (t : Track (n+1))
    (h : t.holds (slot (n+1)) D z) (f : Single D D.n) : Pass n (D.n+2) := by
  have l := (R5ZHZYBare.left (n+1)).trans (R5ZBareReverse.space (n+1))
  have size := t.width h f
  have a := f.bound (n:=D.n-2) (by omega)
  have b := a.trans (lower_bound _)
  rw [show D.n-2+2 = D.n by omega] at b
  exact pay (l.trans_le ((t.force h).trans b))

end
end R5ZBareSchedule
