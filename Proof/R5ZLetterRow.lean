import R5ZLetterCrown

/-! 逐格读最高标。直接搬动只改地址号；新增的格子分别按 L、B 截断。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
variable {A B C : Table} {j i a n : ℕ} {h k : Addr} {r : Option Addr}

def Slot (A : Table) (i j : ℕ) : Option Addr → Prop
  | none => ∀ g, ¬ A g i j
  | some h => A h i j ∧ ∀ g, A g i j → g ≤ h

theorem slot_exists (A : Table) (i j : ℕ) : ∃ r, Slot A i j r := by
  by_cases y : ∃ h, A h i j
  · obtain ⟨h,z⟩ := slot_max y;exact ⟨some h,z⟩
  exact ⟨none,fun g b => y ⟨g,b⟩⟩

theorem slot_cmp (b : Slot B i j r) (c : Slot C i j r) (e : Same B C j) (l : i < j) :
    B h i j ↔ C h i j := by
  cases r with
  | none => exact ⟨fun k => (b _ k).elim,fun k => (c _ k).elim⟩
  | some f =>
    exact ⟨fun y => lower c.1 ((e.loc l).mp (loc y)) (b.2 _ y),
      fun y => lower b.1 ((e.loc l).mpr (loc y)) (c.2 _ y)⟩

theorem slot_map (u : A.Slide B a 1 n) (w : j < n) (b : a ≤ i) (l : i < j) (z : Slot A i j r) :
    Slot B (i+1) (j+1) (r.map (Addr.map (push a 1))) := by
  rw [←push_right b,←push_right (b.trans l.le)]
  cases r with
  | none =>
    intro g v
    obtain ⟨h,k,_⟩ := (u.back w l (Scale.Group.last u.strict i) v).2
    exact z h k
  | some h =>
    refine ⟨u.carry w z.1,?_⟩
    intro g v
    obtain ⟨_,k,t⟩ := (u.back w l (Scale.Group.last u.strict i) v).2
    exact t.trans ((Addr.strict u.strict).monotone (z.2 _ k))

theorem slot_gap (u : A.Slide B a 1 n) (w : j < n) (l : a < j) (z : Slot A a j r)
    (y : Slot B a (a+1) (some k))
    (valid : ∀ h, A h a j → h.map (push a 1) < k → Loc B a (h.map (push a 1))) :
    Slot B a (j+1) (r.map (fun h => min k (h.map (push a 1)))) := by
  have f : Scale.Group (push a 1) a a := ⟨by rw [push_at];omega,fun _ b => (push_left b).trans_lt b⟩
  rw [←push_right l.le]
  cases r with
  | none =>
    intro g v
    obtain ⟨h,k,_⟩ := (u.back w l f v).2
    exact z h k
  | some h =>
    refine ⟨?_,?_⟩
    · apply (u.member w l f).mpr
      refine ⟨?_,h,z.1,min_le_right _ _⟩
      rw [push_at]
      dsimp only
      rcases le_or_gt k (h.map (push a 1)) with b|b
      · rw [min_eq_left b];exact .inr y.1
      rw [min_eq_right b.le];exact .inr (lower y.1 (valid h z.1 b) b.le)
    intro g v
    obtain ⟨_,k',t⟩ := (u.back w l f v).2
    exact le_min (y.2 _ (u.middle w l le_rfl (Nat.lt_succ_self _) v))
      (t.trans ((Addr.strict u.strict).monotone (z.2 _ k')))
end R5Z.Letter
