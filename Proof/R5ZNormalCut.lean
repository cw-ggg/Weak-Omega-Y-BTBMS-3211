import R5ZNormalRead
/-! 指定首次截点保留合法性。 -/
set_option autoImplicit false
namespace R5Z.Charge
variable {α : Type} {u v w : Layer α} {p : ℕ → Bool}

theorem trim_support (a : trim p u = some w) : trace w <+: trace u := by
  induction u generalizing w with
  | low => contradiction
  | tree h u v iu iv =>
    rw [trim_tree,trimStep.eq_def] at a
    split at a
    · cases a; rw [trace_tree,trace_tree]; exact ⟨_,rfl⟩
    split at a
    · next x e =>
      cases a
      obtain ⟨r,t⟩ := iu e
      rw [trace_tree,trace_tree]
      refine ⟨r ++ trace v,?_⟩
      rw [List.cons_append,← t,List.append_assoc]
      simp [show trace (Layer.low ([] : List α)) = [] from rfl]
    obtain ⟨x,e,rfl⟩ := Option.map_eq_some_iff.mp a
    obtain ⟨r,t⟩ := iv e
    rw [trace_tree,trace_tree]
    exact ⟨r,by rw [List.cons_append,List.append_assoc,t]⟩

namespace Table
open Ordinal
open scoped Ordinal
variable {T : Table α} {b : Ordinal.{0}}

theorem trim_le (T : Table α) (a : trim p u = some w) : T.val w ≤ T.val u := by
  induction u generalizing w with
  | low => contradiction
  | tree h u v iu iv =>
    rw [trim_tree,trimStep.eq_def] at a
    split at a
    · cases a
      rw [val_tree,val_tree,show T.val (.low []) = 0 from T.zero,add_zero,add_zero]
      exact (opow_le_opow_right omega0_pos le_self_add).trans le_self_add
    split at a
    · next x e =>
      cases a
      rw [val_tree,val_tree,show T.val (.low []) = 0 from T.zero,add_zero]
      exact (opow_le_opow_right omega0_pos ((isNormal_add_right _).monotone (iu e))).trans le_self_add
    obtain ⟨x,e,rfl⟩ := Option.map_eq_some_iff.mp a
    rw [val_tree,val_tree]
    exact (isNormal_add_right _).monotone (iv e)

theorem Under.trimmed (q : T.Under b u) (a : trim p u = some w) : T.Under b w := by
  induction q generalizing w with
  | low => contradiction
  | @tree h u v he _ ih =>
    rw [trim_tree,trimStep.eq_def] at a
    split at a
    · cases a
      exact .tree (by rw [show T.val (.low []) = 0 from T.zero,add_zero]; exact le_self_add.trans he)
        (.low _)
    split at a
    · next x e =>
      cases a
      exact .tree (((isNormal_add_right _).monotone (T.trim_le e)).trans he) (.low _)
    obtain ⟨x,e,rfl⟩ := Option.map_eq_some_iff.mp a
    exact .tree he (ih e)

theorem Legal.trimmed (q : T.Legal u) (a : trim p u = some w) : T.Legal w := by
  induction q generalizing w with
  | low => contradiction
  | tree l _ cap b iu iv =>
    rw [trim_tree,trimStep.eq_def] at a
    split at a
    · cases a; exact .tree (.low _) (.low _) (fun _ m => by contradiction) (.low _)
    split at a
    · next x e =>
      cases a
      exact .tree (iu e) (.low _) (fun j m => cap j ((trim_support e).mem m)) (.low _)
    obtain ⟨x,e,rfl⟩ := Option.map_eq_some_iff.mp a
    exact .tree l (iv e) cap (b.trimmed e)

theorem Normal.clipped {c d : Code α} (s : T.Sorted) (q : T.Normal c) (a : clip p c = some d) :
    T.Normal d ∧ T.eval d ≤ T.eval c := by
  rw [← pack_read q.reduced,clip_pack] at a
  obtain ⟨x,e,rfl⟩ := Option.map_eq_some_iff.mp a
  refine ⟨((q.legal s).trimmed e).pack s,?_⟩
  rw [T.eval_pack,← pack_read q.reduced,T.eval_pack]
  exact T.trim_le e

end Table
end R5Z.Charge
