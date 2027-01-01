import R5ZCantorQueryNative
/-! Reconstruct each original block after checking its list of recursive answers. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Cantor.Queries
variable {α : Type} [LinearOrder α] {q : Queries α} {N : Names α}
variable {S : α → Prop} {read : List α → α} {C : Codec α}

def retain (q : Queries α) (d : α) (ys : List α) :=
  if q.support d = ys then some d else none

omit [LinearOrder α] in
theorem list_id {xs : List α} {f : α → Option α} (h : ∀ x ∈ xs, f x = some x) :
    xs.mapM f = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,h _ List.mem_cons_self,ih (fun _ k => h _ (.tail _ k))];rfl

namespace Alphabet
variable (a : q.Alphabet N S read)
include a

theorem self (x : α) (h : Fixed N x) : q.convert q.retain read x = some x := by
  refine a.step.induct (P:=fun t => q.convert q.retain read t = some t) ?_ h
  intro t k ih
  rw [a.step.equation _ _ k]
  have e : q.prepare q.retain (q.convert q.retain read) t = some (q.blocks t) := by
    apply list_id
    intro d m
    rw [applyBlock,list_id (fun y n => ih y (List.mem_flatMap.mpr ⟨_,m,n⟩)),Option.bind_some]
    exact if_pos rfl
  rw [e,Option.map_some,a.back _ k]

theorem whole_self (c : C.Correct N) (x : N.point) :
    q.value C C q.retain read (N.raw x) = some (N.raw x) := by
  have e : AllFixed N N (q.convert q.retain read) := fun y h => ⟨_,a.self _ h,rfl⟩
  obtain ⟨z,g,t⟩ := e.whole c c x
  obtain rfl := N.unique t
  exact g
end Alphabet
end R5Z.Cantor.Queries
