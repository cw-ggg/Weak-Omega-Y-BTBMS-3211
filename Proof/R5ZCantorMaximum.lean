import R5ZCantorThinInverse
/-! The maximum in Expr::top and deletion of the first matching term in thin(). -/
set_option autoImplicit false
namespace R5Z.Cantor.Weak
open Form
open Ordinal hiding zero
open scoped Ordinal
variable {a : Pack} {x y : Word}

theorem leaf_order (p : ω ^ Y.score x = Y.score x) (q : ω ^ Y.score y = Y.score y) :
    x ≤ y ↔ Y.score x ≤ Y.score y := by
  rw [← not_lt,← not_lt]
  have v := ylt _ _ q p
  rw [Ylt,decide_eq_true_eq] at v
  exact not_congr v

theorem maximum (v : Normal Y.score a.term) (h : top a = some x) :
    x ∈ leaves a.term ∧ ∀ y ∈ leaves a.term, y ≤ x := by
  rw [top,top_eq a.bound] at h
  refine ⟨first_mem h,fun y m => ?_⟩
  obtain ⟨z,e,l⟩ := greatest v m
  obtain rfl := Option.some.inj (e.symm.trans h)
  exact (leaf_order (supported v _ m).1 (supported v _ (first_mem h)).1).mpr l

theorem no_leaf (v : Normal Y.score a.term) (h : top a = none) : leaves a.term = [] := by
  rw [top,top_eq a.bound] at h
  by_contra w
  obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ w
  obtain ⟨_,e,_⟩ := greatest v m
  rw [h] at e;contradiction

theorem max_fold {xs : List Word} {z : Word} (m : x ∈ xs) (p : z ≤ x) (q : ∀ y ∈ xs, y ≤ x) :
    xs.foldl max z = x := by
  have aux (ws : List Word) (k : ∀ y ∈ ws, y ≤ x) : ws.foldl max x = x := by
    induction ws with
    | nil => rfl
    | cons y ys ih =>
      rw [List.foldl_cons,max_eq_left (k _ List.mem_cons_self)]
      exact ih (fun a h => k _ (List.mem_cons_of_mem _ h))
  induction xs generalizing z with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.foldl_cons]
    have f : ∀ a ∈ ys, a ≤ x := fun a h => q _ (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp m with rfl|m
    · rw [max_eq_right p];exact aux _ f
    exact ih m (max_le p (q _ List.mem_cons_self)) f

theorem top_scan (v : Normal Y.score a.term) :
    (top a).getD [] = (leaves a.term).foldl max [] := by
  cases z : top a with
  | none => rw [no_leaf v z];rfl
  | some x =>
    obtain ⟨m,k⟩ := maximum v z
    exact (max_fold (z:=[]) m (by cases x with | nil => exact le_rfl | cons => exact le_of_lt ((List.lt_iff_lex_lt _ _).mpr .nil)) k).symm

theorem normalized_parts (h : Normal Y.score a.term) :
    (normalize Ylt (pieces a)).term = a.term := by
  obtain ⟨p,k⟩ := all_pieces h
  obtain ⟨q,w⟩ := normalize_spec ylt (pieces a) p
  exact Normal.unique Y.identify q h (w.trans k)

theorem normalized_tail (h : Normal Y.score a.term) {e t : Form Word}
    (w : a.term = more e t) : (normalize Ylt (pieces a).tail).term = t := by
  rw [w] at h
  cases h with
  | add _ q _ _ =>
    have m : (pieces a).tail.map Sized.term = parts t := by
      have d := term_parts a
      rw [w] at d
      cases g : pieces a <;> rw [g] at d
      · contradiction
      exact (List.cons.inj d).2
    obtain ⟨p,k⟩ := normalize_spec ylt (pieces a).tail (by
      intro b bmem
      exact (q.member (m ▸ List.mem_map_of_mem (f:=Sized.term) bmem)).1)
    have u := q.parts_val
    rw [← m,List.map_map] at u
    exact Normal.unique Y.identify p q (k.trans u)

theorem remove_front (h : Normal Y.score a.term) {t : Form Word} (w : a.term = more (atom x) t) :
    top a = some x ∧ (offset a).term = (normalize Ylt (pieces a).tail).term := by
  rw [normalized_tail h w,top,top_eq a.bound,offset]
  simp only [w]
  exact ⟨rfl,rfl⟩

end R5Z.Cantor.Weak
