import R4Adjacent

/-! The local first jump only requires the adjacent queries of the departure row.
    A threshold need not be realizable, reduced or even nonempty. -/
set_option autoImplicit false
namespace R4Adjacent
open LetterHeight LetterBridge
open WeakE.Cover (Shape Reach Control code Hop)
open ThresholdRoute (Path Route Adj Greedy)

variable {X : WeakE.Segment} {s : Row} {u i j p D : Nat} {w : Price}

def FirstAt (s : Row) (w : Price) (i : Nat) : Prop :=
  w ≤ boundary s i ∧ ∀ j < i, boundary s j < w

theorem FirstAt.le (h : FirstAt s w i) (ok : w ≤ boundary s j) : i ≤ j :=
  le_of_not_gt fun bad => (h.2 _ bad).not_ge ok

theorem FirstAt.unique (h : FirstAt s w i) (k : FirstAt s w j) : i = j :=
  le_antisymm (h.le k.1) (k.le h.1)

theorem later_parent (sh : Shape X) (ha : AdjacentAt X.val u)
    (r : Readable u s) (e : X.val.columns[u]? = some (physical u s))
    (hi : i < s.length) (hj : j < s.length) (le : i ≤ j) :
    Path (graph X) (boundary s i) s[i].1 s[j].1 := by
  rcases le.eq_or_lt with rfl | lt
  · exact .nil _
  have ch := chain sh ha
  rw [graph_row r e] at ch
  letI : Trans (Adj (graph X)) (Adj (graph X)) (Adj (graph X)) :=
    ⟨fun h k => ⟨h.1.trans k.1,h.2.trans (k.2.weaken h.1)⟩⟩
  have pair := List.pairwise_iff_getElem.mp ch.pairwise i j (by simpa using hi) (by simpa using hj) lt
  rw [get_marks, get_marks] at pair
  exact pair.2

/-- The occurrence can be fixed in advance. It works simultaneously for all targets. -/
theorem first_tail (sh : Shape X) (ha : AdjacentAt X.val u)
    (r : Readable u s) (e : X.val.columns[u]? = some (physical u s))
    (hi : i < s.length) (first : FirstAt s w i) (path : Walk X w u p) :
    s[i].1 = p ∨ Walk X w s[i].1 p := by
  obtain ⟨a,m,ok,t⟩ := (walk_route sh path).uncons
  have hh := (head_iff_mark sh).mpr ⟨a,m,rfl,ok⟩
  obtain ⟨j,hj,hp,ok'⟩ := (head_index r e).mp hh
  have reach := (later_parent sh ha r e hi hj (first.le ok')).weaken first.1
  rw [hp] at reach
  exact path_tail sh (reach.trans t)

theorem first_jump (sh : Shape X) (ha : AdjacentAt X.val u)
    (r : Readable u s) (e : X.val.columns[u]? = some (physical u s))
    (path : Walk X w u p) :
    ∃ i, ∃ hi : i < s.length, FirstAt s w i ∧ WeakE.Cover.Head X u s[i].1 w ∧
      p ≤ s[i].1 ∧ (s[i].1 = p ∨ Walk X w s[i].1 p) := by
  obtain ⟨a,m,ok,_⟩ := (walk_route sh path).uncons
  have hh := (head_iff_mark sh).mpr ⟨a,m,rfl,ok⟩
  obtain ⟨i,hi,h,le,pre⟩ := first_qualifying r e hh
  have first : FirstAt s w i := ⟨le,pre⟩
  have tail := first_tail sh ha r e hi first path
  refine ⟨i,hi,first,h,?_,tail⟩
  exact tail.elim (fun eq => eq.ge) (fun t => (walk_route sh t).1.le)

theorem first_control (sh : Shape X) (ha : AdjacentAt X.val u)
    (r : Readable u s) (e : X.val.columns[u]? = some (physical u s))
    (ctrl : Control X u p w) :
    ∃ i, ∃ hi : i < s.length, FirstAt s w i ∧ WeakE.Cover.Head X u s[i].1 w ∧
      p ≤ s[i].1 ∧ (s[i].1 = p ∨ Control X s[i].1 p w) := by
  obtain ⟨i,hi,f,h,le,tail⟩ := first_jump sh ha r e ctrl.2.2.2
  exact ⟨i,hi,f,h,le,tail.imp_right fun t => ⟨ctrl.1,ctrl.2.1,ctrl.2.2.1,t⟩⟩

variable {q : WeakE.Cover.Key D}

theorem reach_iff : Reach X q u p ↔ Walk X (code q) u p := by
  refine ⟨fun h => h.route,fun h => ?_⟩
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact .one h
  | head h _ ih => exact .cons h ih

theorem greedy (sh : Shape X) (ha : Adjacent X.val) (path : Walk X w u p) :
    Greedy (graph X) w u p := (walk_route sh path).2.greedy (conditionA sh ha)

theorem first_reach (sh : Shape X) (ha : AdjacentAt X.val u)
    (r : Readable u s) (e : X.val.columns[u]? = some (physical u s))
    (path : Reach X q u p) :
    ∃ i, ∃ hi : i < s.length, FirstAt s (code q) i ∧ Hop X u s[i].1 q ∧
      p ≤ s[i].1 ∧ (s[i].1 = p ∨ Reach X q s[i].1 p) := by
  obtain ⟨i,hi,f,h,le,tail⟩ := first_jump sh ha r e path.route
  exact ⟨i,hi,f,h,le,tail.imp_right reach_iff.mpr⟩

/-- For `Cut.low`, split at any control occurrence. Earlier jumps remain in the
    strict prefix. In the other case a new head at the control parent suffices. -/
theorem low_split (sh : Shape X) (ha : AdjacentAt X.val u)
    (r : Readable u s) (e : X.val.columns[u]? = some (physical u s))
    (hi : i < s.length) (ok : w ≤ boundary s i) (low : code q ≤ w) (path : Reach X q u p) :
    (∃ j, ∃ hj : j < i, FirstAt s (code q) j ∧
      ((s[j]'(hj.trans hi)).1 = p ∨ Reach X q (s[j]'(hj.trans hi)).1 p)) ∨
    (s[i].1 = p ∨ Reach X q s[i].1 p) := by
  obtain ⟨j,_,f,_,_,tail⟩ := first_reach sh ha r e path
  rcases (f.le (low.trans ok)).eq_or_lt with rfl | lt
  · exact .inr tail
  · exact .inl ⟨j,lt,f,tail⟩

/-- No order or distinctness assumptions on the heights of repeated parents. -/
theorem repeated {E : TBMS.Native.Expr} (p : Nat)
    (same : ∀ C, E.columns[u]? = some C → ∀ a ∈ C.entries, a.1 = p+1) : AdjacentAt E u := by
  intro C e i a b ha hb
  have eq (j v : Nat) (h : (C.entries[j]?).map Prod.fst = some (v+1)) : v = p := by
    obtain ⟨x,hx,hv⟩ := Option.map_eq_some_iff.mp h
    exact Nat.succ.inj (hv.symm.trans (same _ e x (List.mem_of_getElem? hx)))
  rw [eq _ _ ha,eq _ _ hb]

/-- Direct input to the search proof. Only the original expression is queried. -/
theorem local_of_graph (sh : Shape X) (ha : ThresholdRoute.ConditionA (graph X)) :
    ∀ u (s : Row), Readable u s → X.val.columns[u]? = some (physical u s) →
    ∀ i (hi : i+1 < s.length), Relation.ReflTransGen
      (fun a b => WeakE.Cover.Head X a b (WordPrice.ν ((letters s).take (i+1))))
      s[i].1 s[i+1].1 := by
  intro u s r e i hi
  have ch := ha u
  rw [graph_row r e, List.isChain_iff_getElem] at ch
  have adj := ch i (by simpa using hi)
  rw [get_marks,get_marks] at adj
  have t : Path (graph X) (boundary s i) s[i].1 s[i+1].1 := adj.2
  rcases path_tail sh t with same | path
  · rw [same]
  · exact path.to_reflTransGen

theorem localA (sh : Shape X) (ha : Adjacent X.val) :
    ∀ u (s : Row), Readable u s → X.val.columns[u]? = some (physical u s) →
    ∀ i (hi : i+1 < s.length), Relation.ReflTransGen
      (fun a b => WeakE.Cover.Head X a b (WordPrice.ν ((letters s).take (i+1))))
      s[i].1 s[i+1].1 := local_of_graph sh (conditionA sh ha)

end R4Adjacent
#print axioms R4Adjacent.localA
#print axioms R4Adjacent.first_jump
#print axioms R4Adjacent.first_control
#print axioms R4Adjacent.first_reach
#print axioms R4Adjacent.greedy
#print axioms R4Adjacent.low_split
#print axioms R4Adjacent.repeated
