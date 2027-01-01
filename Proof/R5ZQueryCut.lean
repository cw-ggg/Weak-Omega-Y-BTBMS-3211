import R5ZCantorQueryNative
/-! 所选供应只需在原供应中向下封闭。非增块词由首块控制。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Cantor.Queries
variable {α : Type} [LinearOrder α] {q : Queries α} {N : Names α}
variable {S S' : α → Prop} {read : List α → α} {x y : α}

structure SupplyCut (S S' : α → Prop) : Prop where
  sub : ∀ d, S' d → S d
  down : ∀ d e, S d → S' e → d < e → S' d

namespace SupplyCut
variable (a : q.Alphabet N S read) (s : SupplyCut S S')
include s

theorem word {ds es : List α} (h : q.ValidBlocks S ds) (k : ds < es)
    (u : ∀ e ∈ es, S' e) : ∀ d ∈ ds, S' d := by
  obtain ⟨ne,v,o,_⟩ := h
  cases ds with
  | nil => contradiction
  | cons x xs =>
    have hx : S' x := by
      change List.Lex (· < ·) _ _ at k
      cases k with
      | rel l => exact s.down _ _ (v _ List.mem_cons_self) (u _ List.mem_cons_self) l
      | cons => exact u _ List.mem_cons_self
    intro d m
    have l : d ≤ x := by
      rcases List.mem_cons.mp m with rfl|i
      · exact le_rfl
      exact (List.pairwise_cons.mp o).1 _ i
    exact l.eq_or_lt.elim (fun e => e.symm ▸ hx) (s.down _ _ (v _ m) hx)

include a

theorem below (h : Fixed N x) (u : ∀ d ∈ q.blocks x, S' d) (v : Fixed N y)
    (l : N.score y < N.score x) : ∀ d ∈ q.blocks y, S' d :=
  s.word (a.valid v) ((a.lt _ _ v h).mp l) u

theorem below_eq (h : Fixed N x) (u : ∀ d ∈ q.blocks x, S' d) (v : Fixed N y)
    (l : N.score y ≤ N.score x) : ∀ d ∈ q.blocks y, S' d := by
  rcases l.eq_or_lt with e|k
  · rw [N.identify _ _ v e];exact u
  exact s.below a h u v k

theorem calls (h : Fixed N x) (u : ∀ d ∈ q.blocks x, S' d) (m : y ∈ q.calls x) :
    ∀ d ∈ q.blocks y, S' d :=
  s.below a h u (a.step.descend h m).1 (a.step.descend h m).2.1
end SupplyCut
end R5Z.Cantor.Queries
