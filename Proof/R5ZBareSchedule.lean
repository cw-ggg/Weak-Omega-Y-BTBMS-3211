import R5ZBareScheduleEdge
/-! 裸尾上端的等式、逐支的通过以及实际物理树的局部首宽判据。 -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace R5ZBareSchedule
open R5ZBareClock Ordinal
open R5PointAnchor (child)
open R5WReselectReview (Cut)
open R5ZFullPairRank (dst)
open R5ZHZYBare (A)
noncomputable section
local notation "ρ" => R5TriProbe.R
abbrev U := dst 0 false

theorem all_pass : ρ U = Y ↔ ∀ n, ∃ m, Pass n m := by
  constructor
  · intro h n
    exact (exact_pass n).mpr ((R5PointAnchor.smaller (R5ZFullPairRank.live 0 false).ne _).trans_eq h)
  exact fun h => equality fun i => by obtain ⟨m,p⟩ := h i;exact ⟨i,m,le_rfl,p⟩

theorem all_local (f : ℕ → ℕ) : ρ U = Y ↔ ∀ n, ∃ m, Local n m (f n) := by
  rw [all_pass]
  exact forall_congr' fun _ => ⟨fun ⟨_,p⟩ => ⟨_,local_of_pass p _⟩,fun ⟨_,p⟩ => ⟨_,p.pass⟩⟩

theorem sparse_local (h : ∀ i, ∃ n m k, i ≤ n ∧ Local n m k) : ρ U = Y := by
  apply equality
  intro i
  obtain ⟨n,m,_,l,p⟩ := h i
  exact ⟨n,m+3,l,p.pass⟩

def Physical (x : Cut) := R5ZHZYPhys.P 1 0 x.val.val

theorem physical {x : Cut} : Physical x ↔ ρ x < ρ U := by
  rw [Physical,R5ZHZYBare.physical_iff x.val.property,R5TriProbe.compare,U,R5ZFullPairRank.raw]

theorem unique : ∃! x : Cut, Escape x := by
  have e : ∃ x : Cut, ρ x = Y := by
    rcases (R5ZHZYMountain.Joint.pair false).eq_or_lt with h|h
    · exact ⟨_,h.symm⟩
    exact R5Series.lowerAt h
  obtain ⟨x,h⟩ := e
  exact ⟨x,escape_iff.mpr h,fun _ q => R5Series.Figure.Gate.Anchor.eq_rank ((escape_iff.mp q).trans h.symm)⟩

theorem counterexample : Y < ρ U ↔ ∃ x, Physical x ∧ R5ZFan.leaf x.val.val ∧ Escape x := by
  constructor
  · intro bad
    obtain ⟨x,h⟩ := R5Series.lowerAt bad
    exact ⟨x,physical.mpr (h.trans_lt bad),(R5ZFan.leaf_iff x).mpr (by rw [h];exact fixed),escape_iff.mpr h⟩
  rintro ⟨x,t,_,l⟩
  exact (escape_iff.mp l).symm.trans_lt (physical.mp t)

/-- 已能分别持续插入其每个孩子的物理叶，只须在共尾多个孩子上统一初宽。 -/
def Reuse := ∀ x, Physical x → R5ZFan.leaf x.val.val →
  (∀ k, ∃ m, Fits (child x k) m) → ∃ m, ∀ j, ∃ k ≥ j, Fits (child x k) m

theorem reuse_iff : Reuse ↔ ρ U = Y := by
  constructor
  · intro h
    refine le_antisymm (le_of_not_gt ?_) (R5ZHZYMountain.Joint.pair false)
    intro b
    obtain ⟨x,t,e,_,p,d⟩ := counterexample.mp b
    obtain ⟨m,r⟩ := h x t e p
    obtain ⟨K,z⟩ := d m
    obtain ⟨k,u,v⟩ := r K
    exact z k u v
  intro h x t e _
  obtain ⟨m,p⟩ := exact_fit.mpr ((physical.mp t).trans_eq h)
  exact ⟨m,fun j => ⟨j,le_rfl,same_width p (leaf_live e).ne j⟩⟩

theorem merge {x : Cut} {m : ℕ} (l : R5PointAnchor.Live (R5PointAnchor.code x))
    (h : ∀ j, ∃ k ≥ j, Fits (child x k) m) : Fits x (m+4) := by
  apply uniform _ l
  intro j
  obtain ⟨k,p,b⟩ := h j
  rcases p.eq_or_lt with rfl|p
  · exact b
  exact b.earlier (R5PointAnchor.increasing l p)

theorem tower_pass {n m : ℕ} (h : ∀ j, ∃ k ≥ j, Fits (floorAt n k) m) : Pass n (m+4) := by
  apply (gate_fit _ _).mp
  apply merge (R5ZHZYBare.live n)
  intro j
  obtain ⟨k,p,b⟩ := h j
  exact ⟨k+2,by omega,b⟩

theorem tower_iff (n : ℕ) : (∃ m, Pass n m) ↔ ∃ m, ∀ j, ∃ k ≥ j, Fits (floorAt n k) m := by
  refine ⟨?_,fun ⟨_,h⟩ => ⟨_,tower_pass h⟩⟩
  rintro ⟨m,h⟩
  exact ⟨m,fun j => ⟨j,le_rfl,same_width ((gate_fit n m).mpr h) (R5ZHZYBare.live n).ne _⟩⟩

theorem upper_escape : Escape U ↔ ∀ n, ∃ m, Pass n m := escape_iff.trans all_pass
end
end R5ZBareSchedule
