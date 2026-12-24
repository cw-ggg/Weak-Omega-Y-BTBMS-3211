import CertificateBridge
import R4ValidityCofinal

/-! Work inside the generated segment, without assuming its well-foundedness. -/
set_option autoImplicit false
namespace R5Local
open WeakE R4Reverse OmegaY.PTO OmegaY.PTO.Gap TBMS.Native TBMSY.BTBMS.NER
open R4Validity Ordinal

abbrev through (u : Segment) := Subrel prior (fun x => prior x u ∨ x = u)
abbrev belowF := Subrel prior (fun x => prior x stack)

private theorem three : Std.Trichotomous prior where
  trichotomous x y h k := by
    apply initial.injective
    exact Subtype.ext (le_antisymm (not_lt.mp (fun t => k ((read_lt_iff _ _).mp t)))
      (not_lt.mp (fun t => h ((read_lt_iff _ _).mp t))))

private theorem before {x y z : Segment} (h : prior x y) (k : prior y z) : prior x z := by
  unfold prior at *
  exact _root_.trans h k

/-- Only the strict initial segment of F has to be well ordered. -/
theorem forward [IsWellOrder BelowF belowF] : omegaType ≤ type belowF := by
  apply (seeds_cofinal 1).2
  rintro _ ⟨n,rfl⟩
  let s := R4Cut.simulation (n+1)
  let labels : Labeling belowF := {
    label := fun w x => s.label w x.val
    lower := by
      intro w x h ne i
      obtain ⟨y,hy,l⟩ := s.lower h ne i
      exact ⟨⟨y,before l x.property⟩,hy,l⟩ }
  obtain ⟨x,lt,hx⟩ := s.seedBelow
  let a : BelowF := ⟨x,before lt (Fn_lt_F _)⟩
  exact (labels.bound (x := a) hx).trans (typein_lt_type _ a).le

/-- Labels need not be unique. Only labels actually in use must have a
response to every raw step. -/
def Steps (u : Segment) (Q : Declared.Order) : Prop :=
  ∃ mark : Expr → Domain Q → Prop, (∃ q, mark u.val q) ∧
    ∀ {x q}, mark x q → ∀ {y}, Raw.Step y x → ∃ p, mark y p ∧ edge Q p q

/-- Recover comparisons from a step test by termination, cofinality, and
least choice among the labels of each generated expression. -/
theorem Steps.embedding {u : Segment} {Q : Declared.Order} (h : Steps u Q) :
    Nonempty (through u ↪r edge Q) := by
  obtain ⟨mark,⟨q₀,rootMark⟩,down⟩ := h
  letI : IsWellOrder (Domain Q) (edge Q) := Q.wo
  have stops (q : Domain Q) : ∀ x, mark x q → Acc Raw.Step x := by
    induction q using Q.wo.wf.induction with
    | h q ih =>
      intro x m
      constructor
      intro y s
      obtain ⟨p,m',lt⟩ := down m s
      exact ih p lt y m'
  have lowered {x y : Segment} {q : Domain Q} (m : mark y.val q) (l : prior x y) :
      ∃ p, mark x.val p ∧ edge Q p q := by
    have path := reachable (stops q _ m) y.property.1 x.property.1 l
    clear l
    generalize x.val = z at path ⊢
    induction path using Relation.TransGen.head_induction_on with
    | single s => exact down m s
    | head s _ ih =>
      obtain ⟨p,t,lt⟩ := ih
      obtain ⟨r,v,k⟩ := down t s
      exact ⟨r,v,_root_.trans k lt⟩
  have least (a : {x // prior x u ∨ x = u}) :=
    Q.wo.wf.has_min {p | mark a.val.val p} (by
      rcases a.property with l|e
      · obtain ⟨p,t,_⟩ := lowered rootMark l
        exact ⟨p,t⟩
      · exact ⟨q₀,by change mark a.val.val q₀; rw [e]; exact rootMark⟩)
  choose f hf using least
  letI := three
  letI := (Subrel.relEmbedding prior (fun x => prior x u ∨ x = u)).trichotomous
  refine ⟨RelEmbedding.ofMonotone f ?_⟩
  intro a b lt
  obtain ⟨p,t,k⟩ := lowered (x := a.val) (y := b.val) (hf b).1 lt
  exact (typein_lt_typein (edge Q)).mp
    (((typein_le_typein (edge Q)).mpr ((hf a).2 p t)).trans_lt ((typein_lt_typein _).mpr k))

/-- The point F itself supplies the strict inequality. -/
theorem strict_program {Q : Declared.Order} (h : Steps stack Q) : omegaType < Q.otp := by
  obtain ⟨e⟩ := h.embedding
  letI : IsWellOrder (Domain Q) (edge Q) := Q.wo
  let t := e ⟨stack,.inr rfl⟩
  let j : belowF ↪r Subrel (edge Q) (fun x => edge Q x t) := {
    toFun := fun x => ⟨e ⟨x.val,.inl x.property⟩,e.map_rel_iff.mpr x.property⟩
    inj' := fun _ _ eq => Subtype.ext (congrArg (fun a : {x // prior x stack ∨ x = stack} => a.val)
      (e.injective (congrArg Subtype.val eq)))
    map_rel_iff' := e.map_rel_iff }
  letI := j.isWellOrder
  exact (forward.trans (j.ordinal_type_le.trans_eq (type_subrel _ t))).trans_lt (typein_lt_type _ t)

/-- An arbitrary cofinal collection of covered layers suffices. -/
def CoversLayers : Prop := ∀ x : BelowF, ∃ n, (prior x.val (layer n) ∨ x.val = layer n) ∧
  ∃ i Q, ValidOrder i Q ∧ Nonempty (through (layer n) ↪r edge Q)

def includeLayer (n : Nat) : InitialSeg (through (layer n)) belowF where
  toFun a := ⟨a.val,by
    rcases a.property with l|e
    · exact before l (Fn_lt_F n)
    · rw [e]; exact Fn_lt_F n⟩
  inj' _ _ e := Subtype.ext (congrArg (fun x : BelowF => x.val) e)
  map_rel_iff' := Iff.rfl
  mem_range_of_rel' a b lt := by
    have l : prior b.val a.val := lt
    refine ⟨⟨b.val,.inl ?_⟩,rfl⟩
    rcases a.property with k|e
    · exact before l k
    · rw [← e]; exact l

theorem localWO (h : CoversLayers) : IsWellOrder BelowF belowF where
  trichotomous x y p q := Subtype.ext (three.trichotomous _ _ p q)
  wf := by
    constructor
    intro x
    obtain ⟨n,l,_,Q,_,⟨e⟩⟩ := h x
    letI : IsWellOrder (Domain Q) (edge Q) := Q.wo
    letI := e.isWellOrder
    have fib : Relation.Fibration (through (layer n)) belowF (includeLayer n) := by
      intro a b k
      obtain ⟨c,rfl⟩ := (includeLayer n).mem_range_of_rel k
      exact ⟨c,(includeLayer n).map_rel_iff.mp k,rfl⟩
    exact Acc.of_fibration _ fib (IsWellFounded.apply _ ⟨x.val,l⟩)

theorem local_eq (h : CoversLayers) : letI := localWO h
    type belowF = omegaType := by
  letI := localWO h
  refine le_antisymm ?_ forward
  apply le_of_forall_lt
  intro o ho
  obtain ⟨x,rfl⟩ := typein_surj belowF ho
  obtain ⟨n,l,i,Q,v,⟨e⟩⟩ := h x
  letI : IsWellOrder (Domain Q) (edge Q) := Q.wo
  letI := e.isWellOrder
  let a : AtMost n := ⟨x.val,l⟩
  change typein belowF (includeLayer n a) < _
  rw [typein_apply]
  exact ((typein_lt_type _ a).trans_le e.ordinal_type_le).trans_le
    ((Original.rank_le (proves_of_valid v)).trans (Original.strict_upper i).le)

/-- Actual round-four certificates imply the hypothesis, with no ordinary
well-order supplied separately. -/
theorem covered (cert : ∀ n, Nonempty (Certificate n)) : CoversLayers := by
  intro x
  obtain ⟨n,l⟩ := CertificateBridge.cofinal x.val x.property
  obtain ⟨c⟩ := cert n
  letI : IsWellOrder (Domain c.T) (edge c.T) := c.T.wo
  letI := three
  letI := (Subrel.relEmbedding prior (fun x => prior x (layer n) ∨ x = layer n)).trichotomous
  exact ⟨n,l,n+1,c.T,c.valid,⟨RelEmbedding.ofMonotone c.put fun a b => (c.compare a b).mpr⟩⟩

theorem iso_of_certificates (cert : ∀ n, Nonempty (Certificate n)) :
    Nonempty (belowF ≃r Before) := by
  letI := localWO (covered cert)
  exact type_eq.mp (local_eq (covered cert))

#print axioms forward
#print axioms Steps.embedding
#print axioms strict_program
#print axioms local_eq
#print axioms iso_of_certificates
end R5Local
