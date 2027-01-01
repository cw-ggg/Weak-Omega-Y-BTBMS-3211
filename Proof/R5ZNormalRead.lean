import R5ZNormal
/-! 非增费用端的反读合法性。 -/
set_option autoImplicit false
namespace R5Z.Charge.Table
open Ordinal
open scoped Ordinal
variable {α : Type} {T : Table α} {c e v : Code α} {h i : ℕ} {a : Ordinal.{0}}

theorem Normal.bound_of_head (s : T.Sorted) (m : T.Normal c)
    (b : T.HeadLE a c) (lt : a < T.leaf h) : T.eval c < T.leaf h := by
  induction m generalizing a with
  | low l => exact (s.low l).trans_le (s.mono.monotone (Nat.zero_le _))
  | atom j => exact (show T.leaf j ≤ a from b).trans_lt lt
  | @plus e v _ _ _ _ y _ ih =>
    have w := (show T.eval e ≤ a from b).trans_lt lt
    have p : IsPrincipal (· + ·) (T.leaf h) := (T.fixed h) ▸ isPrincipal_add_omega0_opow _
    exact p (((isNormal_opow one_lt_omega0).strictMono w).trans_eq (T.fixed h)) (ih y w)

theorem Normal.top_bound (s : T.Sorted) (m : T.Normal c)
    (t : top c = some i) (lt : i < h) : T.eval c < T.leaf h := by
  induction m with
  | low => contradiction
  | atom j => obtain rfl := (Option.some.inj t : j = i);exact s.mono lt
  | @plus e v ne nv _ _ b ih _ =>
    have w := ih t
    have p : IsPrincipal (· + ·) (T.leaf h) := (T.fixed h) ▸ isPrincipal_add_omega0_opow _
    exact p (((isNormal_opow one_lt_omega0).strictMono w).trans_eq (T.fixed h))
      (nv.bound_of_head s b w)

theorem eval_ge_leaf (T : Table α) (x : i ∈ codeTrace c) : T.leaf i ≤ T.eval c := by
  induction c with
  | low => contradiction
  | atom h => obtain rfl := List.mem_singleton.mp x; exact le_rfl
  | plus e v ie iv =>
    rcases List.mem_append.mp x with p|p
    · exact ((T.fixed i).symm.trans_le (opow_le_opow_right omega0_pos (ie p))).trans le_self_add
    exact (iv p).trans le_add_self

theorem inside_subset (z : i ∈ trace (inside c)) : i ∈ trace (read c) := by
  cases c with
  | low | atom => contradiction
  | plus e v =>
    cases e with
    | atom j => rw [read_plus,trace_tree]; exact List.mem_cons_of_mem _ (List.mem_append_right _ z)
    | low | plus => exact z

theorem Normal.cap (s : T.Sorted) (m : T.Normal c) (p : top c = some h) :
    ∀ j ∈ trace (inside c), j ≤ h := by
  intro j z
  apply le_of_not_gt
  intro d
  have f := (support _ j).mpr (inside_subset z)
  rw [pack_read m.reduced] at f
  exact (m.top_bound s p d).not_ge (T.eval_ge_leaf f)

theorem inside_legal (q : T.Legal (read c)) : T.Legal (inside c) := by
  cases c with
  | low | atom => exact .low _
  | plus e v =>
    cases e with
    | atom j => rw [read_plus] at q; cases q with | tree _ t _ _ => exact t
    | low | plus => exact q

theorem Normal.fee (m : T.Normal c) (p : top c = some h) :
    T.leaf h + T.val (inside c) = T.eval c := by
  rw [← T.eval_charge h (T.eval_pack _),(pack_read_both m.reduced).2 _ p]

theorem Legal.weaker {u : Layer α} {b : Ordinal.{0}} (p : T.Under a u) (q : a ≤ b) :
    T.Under b u := by
  induction p with
  | low => exact .low _
  | tree x _ ih => exact .tree (x.trans q) ih

theorem Normal.under (m : T.Normal c) (b : T.HeadLE a c)
    (l : T.Legal (read c)) : T.Under a (read c) := by
  cases m with
  | low => exact .low _
  | atom j =>
    change T.Under a (.tree j (.low []) (.low []))
    exact .tree (by rw [show T.val (.low []) = 0 from T.zero, add_zero];exact b) (.low _)
  | @plus e v ne _ y _ _ =>
    obtain ⟨i,p⟩ := y
    rw [read_plus,p,Option.getD_some] at l ⊢
    cases l with
    | tree _ _ _ x =>
      have w := (ne.fee p).trans_le b
      exact .tree w (Legal.weaker x w)

theorem Normal.legal (s : T.Sorted) (m : T.Normal c) : T.Legal (read c) := by
  induction m with
  | low => exact .low _
  | atom i => exact .tree (.low _) (.low _) (fun _ p => by contradiction) (.low _)
  | @plus e v ne nv y _ b ie iv =>
    obtain ⟨i,p⟩ := y
    rw [read_plus,p,Option.getD_some]
    exact .tree (inside_legal ie) iv (ne.cap s p) (by rw [ne.fee p]; exact nv.under b iv)

theorem normal_iff (s : T.Sorted) (c : Code α) :
    T.Normal c ↔ T.Legal (read c) ∧ Reduced c := by
  refine ⟨fun m => ⟨m.legal s,m.reduced⟩,fun ⟨l,r⟩ => ?_⟩
  rw [← pack_read r]; exact l.pack s

theorem legal_iff (s : T.Sorted) (u : Layer α) : T.Legal u ↔ T.Normal (pack u) := by
  refine ⟨fun l => l.pack s,fun m => ?_⟩
  simpa only [read_pack] using m.legal s

theorem bijective (s : T.Sorted) : Set.BijOn pack {u | T.Legal u} {e | T.Normal e} := by
  refine ⟨fun _ p => (legal_iff s _).mp p,fun u _ v _ e => ?_,fun e m => ?_⟩
  · simpa only [read_pack] using congrArg read e
  change T.Normal e at m
  exact ⟨read e,m.legal s,pack_read m.reduced⟩

end R5Z.Charge.Table
