import R5ZCantorAssign
/-! Every index in the two actual tables occurs, including when a leading high term is absorbed. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Cantor.Named
open R5Z.Cantor.Small (Label score)
open R5Z.ChargeLabel (Layer Valid budget oldLeaves)
variable {H α : Type} [LinearOrder H] [LinearOrder α]
variable {C : Codec α} {N : Names α} {w : Books H α}
variable {ts : List (Named H α)} {t : Named H α} {n : ℕ} {u : Layer}

namespace Assigned

theorem high (e : Assigned C w t u) (o : w.high.Pairwise (· < ·)) (i : ℕ) :
    i ∈ Charge.trace u ↔ ∃ h ∈ heads t, w.high[i]? = some h := by
  induction e with
  | tail =>
    change i ∈ ([] : List ℕ) ↔ ∃ h ∈ ([] : List H), _
    simp
  | @node h j s t a b k _ _ l r =>
    change i ∈ j :: (Charge.trace a ++ Charge.trace b) ↔ ∃ x ∈ h :: (heads s ++ heads t), _
    have eq : i = j ↔ w.high[i]? = some h := by
      rw [← Table.lookup o,k,Option.some.injEq,eq_comm]
    simp only [List.mem_cons,List.mem_append,l,r,eq,or_and_right,exists_or,exists_eq_left]

theorem low (p : C.Correct N) (v : Table.Valid N.score w.old)
    (e : Assigned C w t u) (k : Codec.Native N (values t)) (i : ℕ) :
    i ∈ oldLeaves u ↔ ∃ x ∈ values t, ∃ a ∈ leaves (C.read x).term, w.old[i]? = some a := by
  induction e with
  | @tail x a g =>
    obtain ⟨z,f⟩ := k _ (List.mem_singleton_self _)
    have normal : Normal N.score (C.read x).term := by rw [← f];exact (p.read z).1
    obtain ⟨h,_,q⟩ := Table.compressed v normal g
    rw [oldLeaves,h.rebuild,Table.collect_eq (ChargeLabel.height_eq a.term).le,q]
    change _ ↔ ∃ y ∈ [x], _
    simp
  | @node h j s t a b _ _ _ l r =>
    change Codec.Native N (values s ++ values t) at k
    have x := l (fun y g => k y (List.mem_append_left _ g))
    have y := r (fun z g => k z (List.mem_append_right _ g))
    rw [oldLeaves,List.mem_append,x,y]
    change _ ↔ ∃ z ∈ values s ++ values t, _
    simp only [List.mem_append,or_and_right,exists_or]

end Assigned
end R5Z.Cantor.Named
