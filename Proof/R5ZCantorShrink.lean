import R5ZCantorReindex
/-! A head has the same dense representative after any strictly increasing
    change of the names it actually uses. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Cantor.Queries
variable {α β : Type} {q : Queries α} {N : Names α} {H : α → Prop}
variable {C : Codec α} {f : α → Option α} {d e : α}

abbrev Relabel (α : Type) := (α → Option α) → α → Option α

def shrink [LinearOrder α] (q : Queries α) (C : Codec α) (u : Relabel α) (d : α) :=
  u (C.low (q.support d)) d

def Tagged (C : Codec α) (xs : List α) : Prop := ∀ x ∈ xs, ∃ i, x = C.tag i

namespace Reletter
variable [LinearOrder α] {u : Relabel α} (a : Reletter q N H u)
include a

theorem forward (v : H d) (h : On N N f (q.support d)) (t : u f d = some e) :
    H e ∧ (q.support d).mapM f = some (q.support e) := by
  obtain ⟨x,r,j,k⟩ := a.run d v f h
  obtain rfl := Option.some.inj (r.symm.trans t)
  exact ⟨j,k⟩

theorem lower (p : C.Correct N) (v : H d) :
    ∃ e, q.shrink C u d = some e ∧ H e ∧ (q.support d).mapM (C.low (q.support d)) = some (q.support e) :=
  a.run _ v _ (indexed p (a.valid _ v))

theorem normal (p : C.Correct N) (v : H d) (h : On N N f (q.support d))
    (t : u f d = some e) : q.shrink C u e = q.shrink C u d := by
  obtain ⟨w,k⟩ := a.forward v h t
  obtain ⟨b,m,_⟩ := a.lower p w
  exact m.trans (a.compose _ v _ h _ t _ (indexed p (a.valid _ w)) b m _
    (fun _ i => same_index (a.valid _ w) k i C)).symm

theorem expand (p : C.Correct N) (v : H d) :
    (q.shrink C u d).bind (u (C.high (q.support d))) = some d := by
  obtain ⟨e,t,w,k⟩ := a.lower p v
  have low : On N N (C.low (q.support d)) (q.support d) := indexed p (a.valid _ v)
  have high : On N N (C.high (q.support d)) (q.support e) :=
    low.after k (.identical (a.valid _ v).fixed) (fun _ i => restore p i)
  obtain ⟨x,r,_⟩ := a.run _ w _ high
  have z := a.compose _ v _ low e t _ high _ r some (fun _ i => restore p i)
  rw [t,Option.bind_some,r,← z,a.identity _ v some (fun _ _ => rfl)]

theorem numbered (p : C.Correct N) (v : H d) {xs : List α} (w : Table.Valid N.score xs)
    (m : q.support d ⊆ xs) :
    ∃ e, u (C.low xs) d = some e ∧ H e ∧ Tagged C (q.support e) ∧
      (q.support d).mapM (C.low xs) = some (q.support e) := by
  obtain ⟨e,t,y,k⟩ := a.run _ v _ ((indexed p w).sub m)
  refine ⟨_,t,y,?_,k⟩
  intro z i
  obtain ⟨x,j,b⟩ := Table.memberRight (Table.map_iff.mp k) i
  exact ⟨_,Option.some.inj (b.symm.trans (indexed_tag C (m j)))⟩
end Reletter
end R5Z.Cantor.Queries
