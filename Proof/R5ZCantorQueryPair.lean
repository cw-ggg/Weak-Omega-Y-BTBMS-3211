import R5ZCantorQueryInverse
/-! Bidirectional conversion of fixed points from finite letter comparisons.
    Only one of the two local inverse implications is required. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Cantor.Queries
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {q : Queries α} {r : Queries β} {N : Names α} {M : Names β}
variable {S : α → Prop} {T : β → Prop} {read : List α → α} {load : List β → β}
variable {g : BlockMap α β} {j : BlockMap β α} {x : α} {y : β}

structure Pair (q : Queries α) (N : Names α) (S : α → Prop) (r : Queries β) (M : Names β)
    (T : β → Prop) (g : BlockMap α β) (j : BlockMap β α) : Prop where
  left : BlockLaw q N S r M T g
  right : BlockLaw r M T q N S j
  recover : Retract q N S r M g j

namespace Pair
variable (a : q.Alphabet N S read) (b : r.Alphabet M T load) (p : Pair q N S r M T g j)
include a b p

theorem forward (h : Fixed N x) : ∃ y, q.convert g load x = some y ∧ Fixed M y ∧
    N.score x = M.score y ∧ r.convert j read y = some x := by
  obtain ⟨y,e,l,_⟩ := (p.left.success a b h).done
  exact ⟨y,e,l,p.left.equal a b p.right p.recover h e,p.left.back a b p.recover h _ e⟩

theorem backward (v : Fixed M y) : ∃ x, r.convert j read y = some x ∧ Fixed N x ∧
    N.score x = M.score y ∧ q.convert g load x = some y := by
  obtain ⟨t,e,k,_⟩ := (p.right.success b a v).done
  obtain ⟨s,rfl,_⟩ := N.fixed k
  have le := p.right.dominates b a v _ e
  obtain ⟨u,i⟩ := N.initial s _ (le.trans (N.read s).le)
  have r' := (N.read u).trans i
  have w : Fixed N (N.raw u) := by rw [Fixed,r'];exact v
  obtain ⟨c,o,_,l,f⟩ := p.forward a b w
  obtain rfl := M.identify _ _ v (r'.symm.trans l)
  exact ⟨_,f,w,r',o⟩

theorem graph (h : Fixed N x) (v : Fixed M y) :
    (q.convert g load x = some y ↔ N.score x = M.score y) ∧
    (r.convert j read y = some x ↔ N.score x = M.score y) := by
  obtain ⟨w,e,_,l,_⟩ := p.forward a b h
  obtain ⟨t,k,_,i,_⟩ := p.backward a b v
  rw [e,k,Option.some.injEq,Option.some.injEq]
  constructor
  · exact ⟨fun u => u ▸ l,fun u => M.identify _ _ v (u.symm.trans l) |>.symm⟩
  exact ⟨fun u => u ▸ i,fun u => (N.identify _ _ h (u.trans i.symm)).symm⟩

end Pair
end R5Z.Cantor.Queries
