import R4ValiditySegment

/-! Cofinality bridge (real-indexed upper-bound paper, Lemma 1.2).
A stopping argument becomes a statement about strict comparisons only via
`Closure.cofinal` on the entire standard class. -/
set_option autoImplicit false
namespace R4Validity
open BTBMS TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw WeakE Relation

/-- Every strictly earlier generated expression occurs by genuine expansions
from an accessible generated upper expression, regardless of its original seed. -/
theorem reachable {x y : Expr} (stops : Acc Raw.Step y) (gy : Generated y)
    (gx : Generated x) (lt : ExprLt x y) : TransGen Raw.Step x y := by
  induction stops with
  | intro y _ ih =>
    obtain ⟨n,z,h,l,t⟩ := cofinal_raw gx gy lt
    have st : Raw.Step z y := by
      refine ⟨?_,n,h⟩
      rintro rfl
      change some Expr.nil = some z at h
      cases h
      exact (irrefl _ : ¬ExprLt Expr.nil Expr.nil) t
    rcases l with l|eq
    · obtain ⟨i,hi⟩ := gy
      exact .tail (ih z st ⟨i,hi.head st⟩ l) st
    · exact .single (eq.symm ▸ st)

theorem accessible_of_stop (b : BTBMS.Std) (stops : Acc Raw.Step (enc b.1)) :
    Acc BTBMS.Std.lt b := by
  let f (c : BTBMS.Std) := enc c.1
  suffices ∀ x, Acc (TransGen Raw.Step) x → ∀ c : BTBMS.Std, f c = x →
      Acc Raw.Step x → Acc BTBMS.Std.lt c from this _ stops.transGen b rfl stops
  intro x h
  induction h with
  | intro x _ ih =>
    rintro c rfl h
    refine .intro c fun d l => ?_
    have path := reachable h (generated_of_std c.2) (generated_of_std d.2) ((lt_iff _ _).mpr l)
    exact ih _ path d rfl (h.inv_of_transGen path)

/-- Only expansions from the actual endpoint need to terminate. -/
theorem of_stop (h : Acc Raw.Step E) : IsWellOrder Segment prior := by
  apply of_endpoint
  apply accessible_of_stop
  rw [read_eq]; exact h

private theorem below (b : Segment) {x : Expr} (h : Raw.Step x b.val) :
    ∃ a : Segment, prior a b ∧ a.val = x := by
  have gx : Generated x := by
    obtain ⟨i,hi⟩ := b.property.1
    exact ⟨i,hi.head h⟩
  obtain ⟨ne,n,hn⟩ := h
  have l := fs_lt b.property.1 ne hn
  have le : ExprLt x E := by
    rcases b.property.2 with h|h
    · exact _root_.trans l h
    · exact h ▸ l
  exact ⟨⟨x,gx,.inl le⟩,l,rfl⟩

theorem stops [IsWellOrder Segment prior] (x : Segment) : Acc Raw.Step x.val :=
  Acc.of_fibration (fun y : Segment => y.val) (fun {a _} h => below a h)
    (IsWellFounded.apply prior x)

theorem wellOrder_iff_stop : IsWellOrder Segment prior ↔ Acc Raw.Step E :=
  ⟨fun h => @stops h topPoint, of_stop⟩

theorem prior_iff [IsWellOrder Segment prior] (x y : Segment) :
    prior x y ↔ TransGen Raw.Step x.val y.val := by
  refine ⟨fun h => reachable (stops y) y.property.1 x.property.1 h, ?_⟩
  suffices ∀ {a b}, TransGen Raw.Step a b → Generated b → ExprLt a b from
    fun h => this h y.property.1
  intro a b h
  induction h with
  | single h =>
    obtain ⟨ne,n,e⟩ := h
    exact fun g => fs_lt g ne e
  | tail _ h ih =>
    intro g
    have gy := g
    obtain ⟨i,hi⟩ := gy
    have l := ih ⟨i,hi.head h⟩
    obtain ⟨ne,n,e⟩ := h
    exact _root_.trans l (fs_lt g ne e)

theorem wellOrder_iff_no_descent : IsWellOrder Segment prior ↔
    ¬∃ f : Nat → Expr, f 0 = E ∧ ∀ n, Raw.Step (f (n+1)) (f n) := by
  rw [wellOrder_iff_stop, ← not_acc_iff_exists_descending_chain, not_not]

/-- This equality follows from cofinality and the comparison well-order.
Every outgoing raw child matters, not just children in a smaller parser domain. -/
theorem step_rank [wo : IsWellOrder Segment prior] (x : Segment) :
    (stops x).rank = rank x := by
  induction x using wo.wf.induction with
  | h x ih =>
    apply le_antisymm
    · apply TBMSY.NativeRank.bound
      intro a t
      obtain ⟨b,l,rfl⟩ := below x t
      exact (ih b l).trans_lt ((Ordinal.typein_lt_typein prior).mpr l)
    · apply le_of_forall_lt
      intro o h
      obtain ⟨y,rfl⟩ := Ordinal.typein_surj prior (h.trans (Ordinal.typein_lt_type prior x))
      have l := (Ordinal.typein_lt_typein prior).mp h
      exact (ih y l).symm.trans_lt (TBMSY.NativeRank.strict (stops x) ((prior_iff y x).mp l))

/-- If the full archive order is only locally accessible, its comparison rank
at each point still agrees with the strict initial-segment type. -/
theorem archive_rank [wo : IsWellOrder Segment prior] (x : Segment) :
    (accessible_of_stop (read x) (by rw [read_eq]; exact stops x)).rank = rank x := by
  induction x using wo.wf.induction with
  | h x ih =>
    apply le_antisymm
    · apply TBMSY.NativeRank.bound
      intro a t
      obtain ⟨b,eq⟩ := initial.mem_range_of_rel (a := x) (b := a) t
      change read b = a at eq
      subst a
      have l := (read_lt_iff _ _).mp t
      exact (ih b l).trans_lt ((Ordinal.typein_lt_typein prior).mpr l)
    · apply le_of_forall_lt
      intro o h
      obtain ⟨y,rfl⟩ := Ordinal.typein_surj prior (h.trans (Ordinal.typein_lt_type prior x))
      have l := (Ordinal.typein_lt_typein prior).mp h
      exact (ih y l).symm.trans_lt (Acc.rank_lt_of_rel _ ((read_lt_iff y x).mpr l))

/-- Use only the fixed-index termination input from Theorem 1.1, at m = 3. -/
theorem of_seed_stop (h : Acc Raw.Step (limitChild 3)) : IsWellOrder Segment prior := by
  apply of_stop
  exact h.inv_of_transGen (reachable h ⟨3,.refl⟩ generatedE (by
    rw [← enc_endpoint, ← enc_seed, lt_iff]; exact endpoint_lt_cap.trans cap_lt_seed))

#print axioms reachable
#print axioms accessible_of_stop
#print axioms of_stop
#print axioms stops
#print axioms wellOrder_iff_stop
#print axioms prior_iff
#print axioms wellOrder_iff_no_descent
#print axioms step_rank
#print axioms archive_rank
#print axioms of_seed_stop
end R4Validity
