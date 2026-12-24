import OmegaY.Expansion.ActualSpliceGeometry
import OmegaY.Expansion.ActualFixedSourceValue
import OmegaY.Expansion.ActualRepresentationDescent

/-! Full column keys and actual sources of weak omega-Y expansion edges. -/

namespace OmegaY.Expansion.SourceEdges
open Canonical Geometry Frame

variable {F G : Frame} {D : Nat} {front : List Nat} {last : Nat} {p : Preparation front last}

/-- Natural column labels, retaining all `D+1` coordinates and the top marker. -/
def key (h : F.Ordered) (D : Nat) (e : RealStoredEdge F) : Keys.Key (D + 1) Nat :=
  Keys.eval (e.keyTemplate h D) (fun c => c.val)

/-- Transport changes only the finite coordinates, with infinity fixed. -/
theorem map_key (h : F.Ordered) (D : Nat) (e : RealStoredEdge F) (μ : Nat → Nat)
    (i : Fin (D + 1)) :
    Keys.eval (e.keyTemplate h D) (fun c => μ c.val) i = WithTop.map μ (key h D e i) := by
  simp only [key, Keys.eval, Pi.toLex_apply]
  cases e.keyTemplate h D i <;> rfl

/-- Block `b` leaves columns before the cut unchanged. -/
def move (p : Preparation front last) (b : Nat) : Nat → Nat :=
  copiedKeyColumn p.root.column (b * (front.length - p.root.column))

theorem move_cut (p : Preparation front last) (b : Nat) :
    move p (b + 1) p.root.column = front.length + b * (front.length - p.root.column) := by
  rw [move, copiedKeyColumn, if_neg (lt_irrefl _), Nat.add_mul, Nat.one_mul]
  have := p.root_before_last
  omega

/-- Climb down from the higher parented node. Every intervening node is real
and has a parent by the upper-step rule of the normal frame. -/
theorem parent_antitone (h : F.Normal) {u v a b : F.Node}
    (hu : Real u) (ha : F.P u = some a) (hb : F.P v = some b)
    (hc : u.1 = v.1) (hi : u.2.val ≤ v.2.val) : b.1.val ≤ a.1.val := by
  rcases hi.eq_or_lt with he | hl
  · have huv : u = v := Executable.ref_injective F (congrArg₂ Ref.mk (congrArg Fin.val hc) he)
    subst v
    have hab := Option.some.inj (ha.symm.trans hb)
    exact le_of_eq (congrArg (fun x : F.Node => x.1.val) hab.symm)
  · let w : F.Node := ⟨v.1, ⟨v.2.val - 1, by have := v.2.isLt; omega⟩⟩
    have hw : w.2.val = v.2.val - 1 := rfl
    have hr : Real w := by unfold Real at *; omega
    have hup : F.upper w = some v :=
      upper_of_refs (before := w) rfl (congrArg₂ Ref.mk rfl (by omega))
    obtain ⟨q, hq, _⟩ := h.upper_step w v hr hup
    exact (h.upper_parent_column_le hq hup hb).trans
      (parent_antitone h hu ha hq hc (by omega))
termination_by v.2.val
decreasing_by omega

/-- The control is the actual last edge and its parent is the cut. -/
theorem control (g : RootGeometry p) :
    g.controlEdge.lower.1.val = front.length ∧
    g.controlEdge.parent.1.val = p.root.column ∧
    g.controlEdge.upper.2.val + 1 = (Frame.ofMountain p.initial).length g.controlEdge.upper.1 :=
  ⟨g.lower_column, congrArg Ref.column g.root_ref, g.top_last⟩

theorem lower_control (g : RootGeometry p) (dim : MountainKeyDimension p.initial D)
    (e : g.LowerEdge) :
    p.root.column ≤ e.val.parent.1.val ∧
    key p.initial_valid.toOrdered D e.val < key p.initial_valid.toOrdered D g.controlEdge := by
  have h := build_normal_of_success p.initial_build
  have hc : e.val.lower.1 = g.lower.1 := Fin.ext (e.property.1.trans g.lower_column.symm)
  have hp := (h.rawParent_eq_P e.val.lower_real).symm.trans e.val.parent_eq
  refine ⟨?_, e.val.key_strict_in_column h dim g.controlEdge hc e.property.2
    (fun c => c.val) (fun _ _ lt => lt)⟩
  exact (control g).2.1.ge.trans (parent_antitone h e.val.lower_real hp g.lower_parent hc
    e.property.2.le)

/-- The same map transports the source parent and every finite key coordinate. -/
structure FromEdge (h : F.Ordered) (old : G.Ordered) (D : Nat)
    (e : RealStoredEdge F) (a : RealStoredEdge G) (μ : Nat → Nat) (y : Nat) : Prop where
  parent : e.parent.1.val = μ a.parent.1.val
  child : e.lower.1.val = y
  bound : key h D e ≤ Keys.eval (a.keyTemplate old D) (fun c => μ c.val)

/-- One physical block. A source at the cut is internal even when the
new child is at the seam. Kept edges are literal inclusions. -/
inductive Origin (g : RootGeometry p) (hl : 1 < last) (D b : Nat)
    (e : RealStoredEdge (Frame.ofMountain (p.spliceMountain hl (b + 1)))) : Prop
  | kept (a : RealStoredEdge (Frame.ofMountain (p.spliceMountain hl b)))
      (same : (p.spliceMountain_preserved_next hl b).storedEdge a = e)
  | internal (a : RealStoredEdge (Frame.ofMountain p.initial.pop))
      (right : p.root.column ≤ a.lower.1.val)
      (src : FromEdge (p.spliceMountain_valid hl (b + 1)).toOrdered p.initial_valid.pop.toOrdered
        D e a (move p (b + 1)) (move p (b + 1) a.lower.1.val))
  | endpoint (a : g.LowerEdge)
      (src : FromEdge (p.spliceMountain_valid hl (b + 1)).toOrdered p.initial_valid.toOrdered
        D e a.val (move p b) (front.length + b * (front.length - p.root.column)))

theorem origin (g : RootGeometry p) (hl : 1 < last) (dim : MountainKeyDimension p.initial D)
    (b : Nat) (e : RealStoredEdge (Frame.ofMountain (p.spliceMountain hl (b + 1)))) :
    Origin g hl D b e := by
  by_cases before : e.lower.1.val < (p.spliceMountain hl b).size
  · obtain ⟨a, ha⟩ := (p.spliceMountain_preserved_next hl b).storedEdge_preimage
      (p.spliceMountain_valid hl (b + 1)).toOrdered e before
    exact .kept a ha
  rw [p.spliceMountain_size] at before
  rcases p.actual_splice_edge_classified g hl D dim b e with
    ⟨atom, _, eq⟩ | ⟨atom, member, hp, hc, hk⟩ | ⟨atom, member, hp, hc, hk⟩
  · have child : e.lower.1.val = atom.child.val := congrArg (fun t => t.child.val) eq
    exact (before (child.trans_lt atom.child.isLt)).elim
  · obtain ⟨initial, mem, rfl⟩ := List.mem_map.mp member
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp mem
    have parent := (congrArg Fin.val hp).trans (p.spliceFact_moved_column b a.parent.1)
    have child := (congrArg Fin.val hc).trans (p.spliceFact_moved_column b a.lower.1)
    have le := Keys.eval_le_of_template_le _ _ (fun c => c.val) (fun _ _ lt => lt) hk
    rw [p.spliceLocalEdgeAtom_nat_eval, p.movedSpliceFact_nat_eval] at le
    rw [p.reduced_block_width] at parent child le
    refine .internal a ?_ ⟨parent, child, le⟩
    by_contra! left
    change e.lower.1.val = copiedKeyColumn _ _ a.lower.1.val at child
    rw [copiedKeyColumn, if_pos left] at child
    unfold Splice.blockWidth at before
    have := p.root_before_last
    omega
  · obtain ⟨initial, mem, rfl⟩ := List.mem_map.mp member
    obtain ⟨a, rfl⟩ := (g.mem_initialSpliceVirtualFacts_iff D initial).mp mem
    have le := Keys.eval_le_of_template_le _ _ (fun c => c.val) (fun _ _ lt => lt) hk
    rw [p.spliceLocalEdgeAtom_nat_eval, g.oldVirtualSpliceFact_nat_eval] at le
    exact .endpoint a ⟨(congrArg Fin.val hp).trans (g.virtualSpliceFact_parent_column D b a),
      congrArg Fin.val hc, le⟩

/-- Origins after any number of blocks, with no intermediate graph in the witnesses. -/
inductive Source (g : RootGeometry p) (D n : Nat) (h : F.Ordered) (e : RealStoredEdge F) : Prop
  | kept (a : RealStoredEdge (Frame.ofMountain p.initial.pop))
      (parent : e.parent.1.val = a.parent.1.val) (child : e.lower.1.val = a.lower.1.val)
      (same : key h D e = key p.initial_valid.pop.toOrdered D a)
  | internal (b : Nat) (hb : b < n) (a : RealStoredEdge (Frame.ofMountain p.initial.pop))
      (right : p.root.column ≤ a.lower.1.val)
      (src : FromEdge h p.initial_valid.pop.toOrdered D e a (move p (b + 1))
        (move p (b + 1) a.lower.1.val))
  | endpoint (b : Nat) (hb : b < n) (a : g.LowerEdge)
      (src : FromEdge h p.initial_valid.toOrdered D e a.val (move p b)
        (front.length + b * (front.length - p.root.column)))

private theorem Source.preserve {g : RootGeometry p} {n : Nat} {before after : Mountain}
    {h : (Frame.ofMountain before).Ordered} {h' : (Frame.ofMountain after).Ordered}
    {e : RealStoredEdge (Frame.ofMountain before)} (src : Source g D n h e)
    (pres : PreservesColumns before after) : Source g D (n + 1) h' (pres.storedEdge e) := by
  have hp : (pres.storedEdge e).parent.1.val = e.parent.1.val := pres.mapNode_column _
  have hc : (pres.storedEdge e).lower.1.val = e.lower.1.val := pres.mapNode_column _
  have hk : key h' D (pres.storedEdge e) = key h D e :=
    pres.storedEdge_key_eval h h' e D (fun c => c.val)
  cases src with
  | kept a pa ch same => exact .kept a (hp.trans pa) (hc.trans ch) (hk.trans same)
  | internal b hb a right s =>
    exact .internal b (Nat.lt_succ_of_lt hb) a right
      ⟨hp.trans s.parent, hc.trans s.child, hk.trans_le s.bound⟩
  | endpoint b hb a s =>
    exact .endpoint b (Nat.lt_succ_of_lt hb) a
      ⟨hp.trans s.parent, hc.trans s.child, hk.trans_le s.bound⟩

theorem source (g : RootGeometry p) (hl : 1 < last) (dim : MountainKeyDimension p.initial D)
    {n : Nat} {result : Mountain} (eq : result = p.spliceMountain hl n)
    (h : (Frame.ofMountain result).Ordered) (e : RealStoredEdge (Frame.ofMountain result)) :
    Source g D n h e := by
  induction n generalizing result with
  | zero =>
    rw [p.spliceMountain_zero] at eq
    subst result
    exact .kept e rfl rfl rfl
  | succ b ih =>
    subst result
    cases origin g hl dim b e with
    | kept a same =>
      subst e
      exact (ih rfl (p.spliceMountain_valid hl b).toOrdered a).preserve
        (p.spliceMountain_preserved_next hl b)
    | internal a right src => exact .internal b (Nat.lt_succ_self _) a right src
    | endpoint a src => exact .endpoint b (Nat.lt_succ_self _) a src

private theorem edge_eq {e a : RealStoredEdge F} (he : e.lower = a.lower) : e = a := by
  have hu := Option.some.inj (e.upper_eq.symm.trans ((congrArg F.upper he).trans a.upper_eq))
  have hp := Option.some.inj (e.parent_eq.symm.trans ((congrArg F.rawParent he).trans a.parent_eq))
  cases e
  cases a
  cases he
  cases hu
  cases hp
  rfl

/-- The control exhausts the old final column together with the lower edges. -/
theorem last_column (g : RootGeometry p) (e : RealStoredEdge (Frame.ofMountain p.initial))
    (col : e.lower.1.val = front.length) :
    e = g.controlEdge ∨ e.lower.2.val < g.controlEdge.lower.2.val := by
  by_cases lt : e.lower.2.val < g.controlEdge.lower.2.val
  · exact .inr lt
  have hc := col.trans (control g).1.symm
  have hu := upper_spec e.upper_eq
  have hv := upper_spec g.controlEdge.upper_eq
  have bound := e.upper.2.isLt.trans_eq ((congrArg (Frame.ofMountain p.initial).length
    (hu.1.trans ((Fin.ext hc).trans hv.1.symm))).trans (control g).2.2.symm)
  exact .inl (edge_eq (Executable.ref_injective _ (congrArg₂ Ref.mk hc (by omega))))

/-- The original prefix embeds into the original mountain with exactly the
same key even under the labels of any chosen copy. -/
theorem prefix_key {m : Mountain} (h : MountainValid m) (D : Nat)
    (a : RealStoredEdge (Frame.ofMountain m.pop)) (μ : Nat → Nat) :
    Keys.eval (((PreservesColumns.pop_prefix m).storedEdge a).keyTemplate h.toOrdered D)
        (fun c => μ c.val) = Keys.eval (a.keyTemplate h.pop.toOrdered D) (fun c => μ c.val) :=
  (PreservesColumns.pop_prefix m).storedEdge_key_eval h.pop.toOrdered h.toOrdered a D
    (fun c => μ c.val)

/-- A complete source certificate for the actual expanded mountain. -/
structure Positive (g : RootGeometry p) (hl : 1 < last) (D n : Nat) (result : Mountain)
    (h : (Frame.ofMountain result).Ordered) : Prop where
  copies : 0 < n
  diagram : result = p.spliceMountain hl n
  dimension : MountainKeyDimension result D
  width : result.size = front.length + n * (front.length - p.root.column)
  cut : g.controlEdge.parent.1.val = p.root.column
  lastEdges : ∀ e : RealStoredEdge (Frame.ofMountain p.initial), e.lower.1.val = front.length →
    e = g.controlEdge ∨ e.lower.2.val < g.controlEdge.lower.2.val
  lower : ∀ a : g.LowerEdge, p.root.column ≤ a.val.parent.1.val ∧
    key p.initial_valid.toOrdered D a.val < key p.initial_valid.toOrdered D g.controlEdge
  edges : ∀ e : RealStoredEdge (Frame.ofMountain result), Source g D n h e

/-- The only geometric assumption is the input dimension. Preparation,
control and all original edge witnesses are recovered from the actual run. -/
theorem actual_positive {input : List Nat} {initial result : Mountain} {n : Nat}
    (build : Canonical.build input = .ok initial) (dim : MountainKeyDimension initial D)
    (run : expandDiagram input n = .ok result) (ne : input ≠ [])
    (nontrivial : ¬ (input.getLast? = some 1 ∨ n = 0)) :
    ∃ (front : List Nat) (last : Nat) (hl : 1 < last) (p : Preparation front last)
      (g : RootGeometry p), input = front ++ [last] ∧ initial = p.initial ∧
      Positive g hl D n result (expandDiagram_valid_of_success (build_success_legal build) run).toOrdered := by
  obtain ⟨middle, y, hl, prep, hi, hm, hr, hn⟩ :=
    nontrivial_representation_preparation build ne run nontrivial
  obtain ⟨g⟩ := prep.root_geometry hl
  have hd : MountainKeyDimension prep.initial D := hm ▸ dim
  exact ⟨1 :: middle, y, hl, prep, g, hi, hm, hn, hr, expandDiagram_key_dimension build dim run,
    (congrArg Array.size hr).trans (prep.spliceMountain_size hl n), (control g).2.1,
    last_column g, lower_control g hd, source g hl hd hr _⟩

/-- All nonempty steps of the executable dynamics, including deletion. -/
theorem next_sources {s : Dynamics.Expr} (ne : s.val ≠ []) (dim : Dynamics.KeyDimension s D)
    (n : Nat) :
    ((s.val.getLast? = some 1 ∨ n = 0) ∧
      Dynamics.diagram (Dynamics.next s n) = (Dynamics.diagram s).pop) ∨
    ∃ (front : List Nat) (last : Nat) (hl : 1 < last) (p : Preparation front last)
      (g : RootGeometry p), s.val = front ++ [last] ∧ Dynamics.diagram s = p.initial ∧
      Positive g hl D n (Dynamics.diagram (Dynamics.next s n))
        (Dynamics.diagram_normal (Dynamics.next s n)).toOrdered := by
  have run := Dynamics.next_diagram_run s n
  by_cases del : s.val.getLast? = some 1 ∨ n = 0
  · have branch : s.val = [] ∨ s.val.getLast? = some 1 ∨ n = 0 := Or.inr del
    have eq : expandDiagram s.val n = .ok (Dynamics.diagram s).pop := by
      simp [expandDiagram, Dynamics.diagram_build s, Except.mapError, branch]
    exact .inl ⟨del, Except.ok.inj (run.symm.trans eq)⟩
  · exact .inr (actual_positive (Dynamics.diagram_build s) dim run ne del)

/-- Numerical coordinate bounds for the same full key used in `FromEdge`. -/
theorem key_bounds {m : Mountain} (h : (Frame.ofMountain m).Normal)
    (dim : MountainKeyDimension m D) (e : RealStoredEdge (Frame.ofMountain m)) :
    e.parent.1.val < e.lower.1.val ∧
    key h.toOrdered D e 0 ≠ ⊤ ∧
    ∀ (i : Fin (D + 1)) (v : Nat), key h.toOrdered D e i = WithTop.some v → v ≤ e.parent.1.val := by
  refine ⟨rawParent_column_lt h.toOrdered e.parent_eq, ?_, ?_⟩
  · have deg := e.degree_le h.rawRowGeometry (dim e.upper)
    simp only [key, Keys.eval, Pi.toLex_apply, e.keyTemplate_finite h.toOrdered 0 deg]
    exact WithTop.coe_ne_top
  · intro i v eq
    simp only [key, Keys.eval, Pi.toLex_apply] at eq
    cases hi : e.keyTemplate h.toOrdered D i with
    | none => simp [hi] at eq
    | some c =>
      have ev : c.val = v := by
        apply WithTop.coe_injective
        simpa only [hi] using eq
      exact ev.ge.trans (e.keyTemplate_column_bound h.toOrdered hi).1

end OmegaY.Expansion.SourceEdges
#print axioms OmegaY.Expansion.SourceEdges.map_key
#print axioms OmegaY.Expansion.SourceEdges.move_cut
#print axioms OmegaY.Expansion.SourceEdges.parent_antitone
#print axioms OmegaY.Expansion.SourceEdges.control
#print axioms OmegaY.Expansion.SourceEdges.lower_control
#print axioms OmegaY.Expansion.SourceEdges.origin
#print axioms OmegaY.Expansion.SourceEdges.source
#print axioms OmegaY.Expansion.SourceEdges.last_column
#print axioms OmegaY.Expansion.SourceEdges.prefix_key
#print axioms OmegaY.Expansion.SourceEdges.actual_positive
#print axioms OmegaY.Expansion.SourceEdges.next_sources
#print axioms OmegaY.Expansion.SourceEdges.key_bounds
