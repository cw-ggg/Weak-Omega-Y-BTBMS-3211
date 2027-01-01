import R5ZChainArmsLayer

/-! 整棵树上的地址四分。更深的 tip 和第二个正次数均不可能。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY.Zero (root arm arm_size tip)
variable {A : Table} {h : Addr} {a i j n m : ℕ}

def Kind (h : Addr) := h = G ∨ (∃ r, 4 ≤ r ∧ h = bare r 0) ∨
  (∃ r, 4 ≤ r ∧ h = bare r 1) ∨ ∃ r t, 4 ≤ r ∧ r < t ∧ h = (bare r 1).tip t 0

theorem Kind.one (v : Kind h) (l : 0 < h.deg) : ∃ r, 4 ≤ r ∧ h = bare r 1 := by
  rcases v with rfl|⟨_,_,rfl⟩|v|⟨_,_,_,_,rfl⟩
  · exact (Nat.lt_irrefl _ l).elim
  · exact (Nat.lt_irrefl _ l).elim
  · exact v
  exact (Nat.lt_irrefl _ l).elim

theorem Layer.kinds (o : Layer A) (m : 4 ≤ j) (b : A h i j) : Kind h := by
  induction j using Nat.strong_induction_on generalizing i h with
  | h j ih =>
    rcases lt_or_ge i 4 with y|y
    · exact .inl (o.cross y m b).1
    have z := Table.lt b
    have t := loc b
    rcases t.root.eq_or_lt with e|e
    · subst i
      cases h with
      | sky => exact (t.pos rfl).elim
      | tip P r d =>
        rcases t.prefix with rfl|f
        · have a : d ≤ 1 := (bare_mono r).le_iff_le.mp (o.all y b)
          rcases (by omega : d = 0 ∨ d = 1) with rfl|rfl
          · exact .inr (.inl ⟨r,y,rfl⟩)
          exact .inr (.inr (.inl ⟨r,y,rfl⟩))
        have a := (Addr.permits_iff (Table.pos f)).mp t.valid.2.2
        obtain ⟨k,u,rfl⟩ := (ih r z y f).one (Nat.zero_lt_of_lt a)
        have e : d = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a)
        exact .inr (.inr (.inr ⟨k,r,u,Table.lt f,by rw [e]⟩))
    exact ih i z y (t.source e)

theorem layer_point (n m : ℕ) : Layer (board (point n m)) := by
  have s := layer_root.copy root.2 (by decide) n
  rw [← R5Series.native _ root.1] at s
  rw [point,R5Series.native _ (by rw [arm_size];omega) (tip n)]
  exact s.copy (tip n) (by omega) m

theorem all_kinds (e : Relation.ReflTransGen (Edge 4) A (board (point n m)))
    (l : 4 ≤ j) (b : A h i j) : Kind h := ((layer_point n m).path e).kinds l b

theorem never_ground (n m : ℕ) : ¬ Ground (board (point n m)) := by
  intro o
  exact (bare_mono 4 (by decide : 0 < 1)).not_ge (o.all le_rfl (third_peak n m).bit)
end R5ZChainArms
