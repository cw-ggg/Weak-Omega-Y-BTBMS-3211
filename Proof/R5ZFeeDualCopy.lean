import R5ZFeeMirrorCopy
/-! 首锚在间隙内时，仍能双向恢复恰在首锚取两裸的判定。 -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {q d f x m i : ℕ} {H h g : Addr}
local notation "μ" => push q d

theorem dual_iff (s : Anchors A) (o : A.Ordered) :
    SlotMax A x 2 secondRow ↔ A secondRow 2 x ∧ ¬ A publicRow 2 x := by
  refine ⟨fun y => ⟨y.bit,fun a => public_lt.not_ge (y.high a)⟩,?_⟩
  rintro ⟨b,n⟩
  refine ⟨b,fun ⦃g⦄ v => le_of_not_gt fun t => n ?_⟩
  exact Table.lower v (Loc.head _ _ _) (s.at_public o v t).1

theorem second_anchor_copy (w : Window A B q d h) (s : Anchors A) (p : 2 ≤ q) (e : publicRow ≤ h)
    (k : q < x) (l : x ≤ q+d) : B secondRow 2 (x+d) ↔ A secondRow 2 x := by
  have r : Round (μ) secondRow secondRow := by
    have u := Round.same (pushMono q d) second_valid
    rw [second_fixed p] at u;exact u
  have g : Group (μ) 2 2 := ⟨by unfold push;split <;> omega,
    fun ⦃i⦄ u => (push_left (u.trans_le p)).trans_lt u⟩
  have n := Nat.lt_succ_of_le l
  rw [← push_right k.le (d:=d)]
  refine ⟨fun u => (w.slide.project n (p.trans_lt k) g r u).2,?_⟩
  intro u
  have a := w.slide.carry n u
  rw [second_fixed p] at a
  rcases p.lt_or_eq with p|rfl
  · rwa [push_left p] at a
  have y := s.same w.same w.last.earlier
  rw [push_at] at a
  exact Table.trans (Table.lower (public_anchor w e) (Table.dest y.second.bit) public_lt.le) a

theorem dual_copy (w : Window A B q d h) (s : Anchors A) (o : A.Ordered) (p : 2 ≤ q) (e : publicRow ≤ h)
    (k : q < x) (l : x ≤ q+d) : SlotMax B (x+d) 2 secondRow ↔ SlotMax A x 2 secondRow := by
  rw [dual_iff (s.same w.same (p.trans_lt w.last.earlier)) w.ord,dual_iff s o,
    second_anchor_copy w s p e k l,public_copy w p (fun _ => e) k l]

theorem below_all (w : Window A B q d h) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
    (k : q < x) (l : q ≤ i) : B.BelowCol (i+d) (x+d) ↔ A.BelowCol i x := by
  rcases lt_or_ge x (q+d+1) with u|u
  · rw [← push_right l];exact below w.slide u k i
  exact iff_of_false (fun ⟨_,y⟩ => (Table.bound y).not_ge (by omega))
    (fun ⟨_,y⟩ => (Table.bound y).not_ge (by omega))
end
end R5Z.Fee
