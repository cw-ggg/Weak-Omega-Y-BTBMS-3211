import R5WColorsBound

set_option autoImplicit false
namespace R5WColors
open BTBMS BTBMS.Scan BTBMS.Closure
open TBMSY.BTBMS.NER Relation

private def stop (n : Nat) : StopData :=
  let c : ColAddr := ⟨[(1,0)], n⟩
  ⟨1, c, c.num 0, 1, [(1, .empty)]⟩

private theorem stop_stack (n i : Nat) :
    stopCols [(1,0)] i (List.replicate (n+1) (pair 1)) = some (stop (i+n)) := by
  induction n generalizing i with
  | zero => simp [stopCols, stopCol, pair, Tree.empty, stop]
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, stopCols, ← List.replicate_succ, ih]
    congr 2; omega

private theorem stop_top (n : Nat) : stopData (top n) = some (stop n) := by
  have h := stop_stack n 0
  rw [Nat.zero_add, List.replicate_succ] at h
  unfold top stack
  rw [List.replicate_succ, stopData_eq_body, stopDataBody, stopF, stopCols, stopCols, stopCol]; exact h

private theorem top_ordinary (n : Nat) : stepKind (top n) = some .ordinary := by
  have l := std_inL (top_std n)
  refine (stepKind_ordinary_iff_unfold (by simp [top, Tree.empty]) l.1 l.2.1).mpr
    ⟨_, stop_top n, by simp [stop], ?_⟩
  rw [ColAddr.resolve_isSome_iff]
  simp [stop, ColAddr.num]; omega

private theorem stack_empty {r m : Nat} {e : EntryAddr} {x : Nat × Forest}
    (hx : (stack r m).entryAt e = some x) : x.2 = Tree.empty := by
  obtain ⟨⟨p, j⟩, i⟩ := e
  cases p with
  | nil =>
    rw [stack, entryAt_nil_D3, List.getElem?_replicate] at hx
    split at hx
    · have hit : x ∈ pair r := List.mem_of_getElem? hx
      simp [pair] at hit; rw [hit]
    · cases hx
  | cons a p =>
    obtain ⟨s,t⟩ := a
    rw [stack, entryAt_cons_D3, List.getElem?_replicate] at hx
    split at hx
    · obtain ⟨y, hy, hh⟩ := Option.bind_eq_some_iff.mp hx
      have hit : y ∈ pair r := List.mem_of_getElem? hy
      simp [pair] at hit
      rw [hit] at hh
      change (Tree.node [] : Forest).entryAt _ = _ at hh
      rw [empty_entryAt_E3] at hh; cases hh
    · cases hx

private theorem top_cases {n : Nat} {e : EntryAddr} {x : Nat × Forest}
    (hx : (top n).entryAt e = some x) :
    x.2 = Tree.empty ∨ x = (0,stack 1 (n+1)) ∧ e = ⟨⟨[],1⟩,0⟩ := by
  obtain ⟨⟨p, j⟩, i⟩ := e
  cases p with
  | nil =>
    rw [top, entryAt_nil_D3] at hx
    match j, i with
    | 0, _ | _+2, _ | 1, _+1 => simp at hx
    | 1, 0 => exact .inr ⟨(Option.some.inj hx).symm,rfl⟩
  | cons a p =>
    obtain ⟨s,t⟩ := a
    rw [top, entryAt_cons_D3] at hx
    match s,t with
    | 0, _ | _+2, _ | 1, _+1 => simp at hx
    | 1, 0 => exact .inl (stack_empty (r := 1) (m := n+1) (e := ⟨⟨p,j⟩,i⟩) hx)

theorem not_bounded_top (n : Nat) : ¬Bounded (n+1) (top n) := by
  intro h
  have he : (top n).entryAt ⟨⟨[],1⟩,0⟩ = some (0,stack 1 (n+1)) := rfl
  have l : relKey 1 (stack 1 (n+1)) < cap (n+1) := h.entry he
  rw [stack_key] at l; exact lt_irrefl _ l

theorem first {n i : Nat} {B : Forest} (hb : expand (top n) i = some B) : Bounded (n+1) B := by
  apply ordinary (std_inL (top_std n)) (top_ordinary n) hb (stop_top n)
  intro e x hx
  rcases top_cases hx with he | ⟨rfl, rfl⟩
  · left; rw [he, relKey_eq_empty.mpr rfl]
    change relKey 0 Tree.empty < relKey 0 (stack 0 (n+1))
    exact (relKey_lt_iff _ _ _).mpr (Forest.empty_lt (by simp [stack, Tree.empty]))
  · exact .inr ⟨stack_key 1 _, List.prefix_refl _⟩

/-- The same archived forest witnesses generation and every height bound. -/
theorem descendants {n : Nat} {x : TBMS.Native.Expr}
    (p : TransGen Raw.Step x (WeakE.Fn n)) :
    ∃ E, R4Validity.enc E = x ∧ IsStd E ∧ Bounded (n+1) E := by
  induction p using TransGen.head_induction_on with
  | single h =>
    obtain ⟨-, i, hi⟩ := h
    rw [← enc_top, R4Validity.fs_eq (std_inL (top_std n))] at hi
    obtain ⟨E, he, hx⟩ := Option.map_eq_some_iff.mp hi
    exact ⟨E, hx, .expand i (top_std n) he, first he⟩
  | head h _ ih =>
    obtain ⟨A,rfl, ha, hA⟩ := ih
    obtain ⟨-, i, hi⟩ := h
    rw [R4Validity.fs_eq (std_inL ha)] at hi
    obtain ⟨E, he, hx⟩ := Option.map_eq_some_iff.mp hi
    exact ⟨E, hx, .expand i ha he, hA.expand (std_inL ha) he⟩

theorem of_lt {n : Nat} {x : TBMS.Native.Expr} (stops : Acc Raw.Step (WeakE.Fn n))
    (g : Raw.Generated x) (lt : TBMS.Native.ExprLt x (WeakE.Fn n)) :
    ∃ E, R4Validity.enc E = x ∧ IsStd E ∧ Bounded (n+1) E :=
  descendants (R4Validity.reachable stops (WeakE.generatedFn n) g lt)

/-- The `j` double columns in a single outer entry, allowing the empty height. -/
def level (j : Nat) : Forest := .node [[], [(0, stack 1 j)]]

theorem zero (n : Nat) : expand (top n) 0 = some (level n) := by
  have l := std_inL (top_std n)
  rw [expand_eq_paperOp (by simp [top, Tree.empty]) l.1 l.2.1,
    paperOp_ordinary_zero (top_ordinary n) (stop_top n)]
  change some (replaceAt 0 0 Tree.empty (0+1)
    (.node ([[]] ++ [[] ++ [(0, stack 1 (n+1))]]))) = _
  rw [spx_replaceAt_succ, stack, List.replicate_succ', spx_replaceAt_zero]
  simp [Tree.empty, Tree.cols, level, stack]

theorem level_step (n : Nat) : Raw.Step (R4Validity.enc (level n)) (R4Validity.enc (top n)) := by
  refine ⟨fun h => ?_, 0, ?_⟩
  · have := (R4Validity.enc_nil _).mp h
    cases this
  · rw [R4Validity.fs_eq (std_inL (top_std n)), zero]; rfl

theorem level_path {j n : Nat} (h : j ≤ n) :
    TransGen Raw.Step (R4Validity.enc (level j)) (WeakE.Fn n) := by
  rw [← enc_top]
  induction h with
  | refl => exact .single (level_step _)
  | step _ ih => exact ih.tail (level_step _)

/-- Carriers include their standardness and the finite bounds, with no well-order assumption. -/
abbrev Carrier (n : Nat) := {E : Forest // IsStd E ∧ Bounded (n+1) E}

theorem marked {n : Nat} {x : TBMS.Native.Expr} (p : TransGen Raw.Step x (WeakE.Fn n)) :
    ∃ A : Carrier n, R4Validity.enc A.val = x := by
  obtain ⟨E,e,g,b⟩ := descendants p
  exact ⟨⟨E,g,b⟩,e⟩

/-- A genuine step extends the certificate and strictly lowers the archive forest.
This alone does not give an ordinal-valued ranking. -/
theorem extend {n : Nat} (A : Carrier n) {y : TBMS.Native.Expr}
    (s : Raw.Step y (R4Validity.enc A.val)) :
    ∃ B : Carrier n, R4Validity.enc B.val = y ∧ B.val < A.val ∧
      ∃ i, expand A.val i = some B.val := by
  obtain ⟨ne,i,hs⟩ := s
  have l := std_inL A.property.1
  rw [R4Validity.fs_eq l] at hs
  obtain ⟨B,h,e⟩ := Option.map_eq_some_iff.mp hs
  exact ⟨⟨B,.expand i A.property.1 h,A.property.2.expand l h⟩,e,
    expand_lt (fun he => ne (he ▸ R4Validity.enc_empty)) l.1 l.2.1 h, i, h⟩

#print axioms descendants
#print axioms of_lt
end R5WColors
