import LetterBridge
import ThresholdRoute

/-! Outer-column responses and the threshold graph of a shaped expression.
    Rows, parent numbers and response endpoints are zero-based, raw labels one-based. -/
set_option autoImplicit false
namespace R4Adjacent
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw LetterHeight WordPrice LetterBridge
open WeakE.Cover (Shape)
open ThresholdRoute (Graph Path Route Adj ConditionA)

abbrev Price := List Letter
abbrev Mark := ThresholdRoute.Head Price
abbrev Walk (X : WeakE.Segment) (w : Price) :=
  Relation.TransGen (fun u p => WeakE.Cover.Head X u p w)

/-- One response. The query and its owner stay fixed as the donor changes. -/
def Response (E : Expr) (u : Nat) (Q : List Entry) (t p : Nat) : Prop :=
  t < u ∧ ∃ C, E.columns[t]? = some C ∧
    ((retain (t+1) (u-t) C.entries Q)[0]?).map Prod.fst = some (p+1)

/-- Query through the earlier entry, excluding the later one. Repeated parents
    require zero steps. -/
def AdjacentAt (E : Expr) (u : Nat) : Prop :=
  ∀ C, E.columns[u]? = some C → ∀ i p q,
    (C.entries[i]?).map Prod.fst = some (p+1) →
    (C.entries[i+1]?).map Prod.fst = some (q+1) →
    Relation.ReflTransGen (Response E u (C.entries.take (i+1))) p q

def Adjacent (E : Expr) : Prop := ∀ u, AdjacentAt E u

variable {X : WeakE.Segment} {s t : Row} {u i p j : Nat} {w : Price}

def boundary (s : Row) (i : Nat) : Price := ν ((letters s).take (i+1))
def marks (s : Row) : List Mark := s.mapIdx fun i a => ⟨a.1, boundary s i⟩

@[simp] theorem length_marks (s : Row) : (marks s).length = s.length := List.length_mapIdx

theorem get_marks (s : Row) (i : Nat) (h : i < (marks s).length) :
    (marks s)[i] = ⟨(s[i]'(by simpa using h)).1, boundary s i⟩ := List.getElem_mapIdx

theorem boundary_step (s : Row) {i : Nat} (h : i+1 < s.length) :
    boundary s i < boundary s (i+1) := by
  have hh : i+1 < (letters s).length := by simpa [letters] using h
  unfold boundary
  rw [List.take_succ_eq_append_getElem hh, ν, ν, List.foldl_append]
  exact lt_push _ _

private theorem unique_row (r : Readable u s) (r' : Readable u t)
    (h : physical u s = physical u t) : s = t := by
  have e := congrArg Column.entries h
  rw [entries_physical, entries_physical] at e
  exact (prefix_of_entries r.good r'.good (e ▸ List.prefix_refl _)).eq_of_length
    (by simpa using congrArg List.length e)

noncomputable def row (X : WeakE.Segment) (u : Nat) : Row := by
  classical
  exact if h : ∃ s, Readable u s ∧ X.val.columns[u]? = some (physical u s) then h.choose else []

theorem row_eq (r : Readable u s) (e : X.val.columns[u]? = some (physical u s)) :
    row X u = s := by
  have h : ∃ s, Readable u s ∧ X.val.columns[u]? = some (physical u s) := ⟨s,r,e⟩
  rw [row, dif_pos h]
  exact unique_row h.choose_spec.1 r (Option.some.inj (h.choose_spec.2.symm.trans e))

theorem locate_row (X : WeakE.Segment) (u : Nat) :
    row X u = [] ∨ Readable u (row X u) ∧ X.val.columns[u]? = some (physical u (row X u)) := by
  classical
  unfold row
  split
  · rename_i h; exact .inr h.choose_spec
  · exact .inl rfl

noncomputable def graph (X : WeakE.Segment) : Graph Price where
  row u := marks (row X u)
  earlier := by
    intro u a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
    rw [get_marks]
    rcases locate_row X u with he | ⟨r,_⟩
    · simp [he] at hi
    · exact r.parent _ (List.getElem_mem _)

theorem graph_row (r : Readable u s) (e : X.val.columns[u]? = some (physical u s)) :
    (graph X).row u = marks s := congrArg marks (row_eq r e)

theorem head_index (r : Readable u s) (e : X.val.columns[u]? = some (physical u s)) :
    WeakE.Cover.Head X u p w ↔ ∃ i, ∃ hi : i < s.length, s[i].1 = p ∧ w ≤ boundary s i := by
  constructor
  · intro hh
    obtain ⟨t,a,⟨v,hv⟩,le⟩ := (head_iff r e).mp hh
    subst s
    refine ⟨t.length,by simp,?_,?_⟩
    · rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]; simp
    · rw [boundary, letters, ← List.map_take, show t.length+1 = (t ++ [(p,a)]).length by simp,
        List.take_left, List.map_append]; exact le
  · rintro ⟨i,hi,rfl,le⟩
    exact head_of_index r e i hi le

theorem head_iff_mark (sh : Shape X) : WeakE.Cover.Head X u p w ↔
    ∃ a ∈ (graph X).row u, a.parent = p ∧ w ≤ a.boundary := by
  constructor
  · intro hh
    obtain ⟨_,C,_,_,_,e,_⟩ := id hh
    obtain ⟨_,hr⟩ := (sh u C e).1
    obtain ⟨s,rfl,_,r⟩ := decompose hr
    obtain ⟨i,hi,hp,hw⟩ := (head_index r e).mp hh
    rw [graph_row r e]
    have hi' : i < (marks s).length := by simpa using hi
    refine ⟨_,List.getElem_mem hi',?_⟩
    rw [get_marks]; exact ⟨hp,hw⟩
  · rintro ⟨a,mem,rfl,ok⟩
    change a ∈ marks (row X u) at mem
    rcases locate_row X u with he | ⟨r,e⟩
    · simp [he, marks] at mem
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    rw [get_marks] at ok ⊢
    exact head_of_index r e i (by simpa using hi) ok

theorem walk_route (sh : Shape X) (h : Walk X w u p) : Route (graph X) w u p := by
  induction h using Relation.TransGen.head_induction_on with
  | single h =>
    obtain ⟨a,m,hp,ok⟩ := (head_iff_mark sh).mp h
    exact ⟨h.1,.cons m ok (hp ▸ .nil _)⟩
  | head h _ ih =>
    obtain ⟨a,m,hp,ok⟩ := (head_iff_mark sh).mp h
    exact ⟨ih.1.trans h.1,.cons m ok (hp.symm ▸ ih.2)⟩

theorem path_tail (sh : Shape X) (h : Path (graph X) w u p) : u = p ∨ Walk X w u p := by
  induction h with
  | nil => exact .inl rfl
  | cons mem ok _ ih =>
    have h := (head_iff_mark sh).mpr ⟨_,mem,rfl,ok⟩
    right
    rcases ih with rfl | t
    · exact .single h
    · exact .head h t

theorem walk_iff_route (sh : Shape X) : Walk X w u p ↔ Route (graph X) w u p := by
  refine ⟨walk_route sh, fun h => ?_⟩
  exact (path_tail sh h.2).resolve_left h.1.ne'

/-- A successful raw response is the first strict crossing of the query price. -/
theorem response_index {Q : Column} {v : Price} (sh : Shape X) (read : WeakE.Cover.Reads u Q v)
    (h : Response X.val u Q.entries j p) :
    ∃ a ∈ (graph X).row j, a.parent = p ∧ ν v < a.boundary ∧
      ((graph X).row j).find? (fun b => decide (ν v < b.boundary)) = some a := by
  obtain ⟨lt,C,e,eq⟩ := h
  obtain ⟨_,hr⟩ := (sh j C e).1
  obtain ⟨s,rfl,rfl,r⟩ := decompose hr
  have rq : WeakE.Cover.Reads (j+(u-j)) Q v := by rwa [Nat.add_sub_of_le lt.le]
  rw [retain_reads hr rq, entries_physical, List.getElem?_drop, Nat.add_zero,
    List.getElem?_map, Option.map_map] at eq
  obtain ⟨a,ha,pa⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp ha
  have lt' := (cursor_boundary s v _ hi).mp le_rfl
  have hi' : cursor (letters s) v < (marks s).length := by simpa using hi
  rw [graph_row r e]
  refine ⟨_,List.getElem_mem hi',?_,?_,?_⟩
  · rw [get_marks]; exact Nat.succ.inj pa
  · rw [get_marks]; exact lt'
  · refine List.find?_eq_some_iff_getElem.mpr ⟨?_,_,hi',rfl,?_⟩
    · rw [get_marks]; exact decide_eq_true lt'
    intro k hk
    have le := (raw_skip_donor_iff (letters s) v k (by simpa [letters] using hk.trans hi)).mp hk
    rw [get_marks]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    exact le

theorem response_path {Q : Column} {v : Price} (sh : Shape X) (read : WeakE.Cover.Reads u Q v)
    (h : Relation.ReflTransGen (Response X.val u Q.entries) j p) : Path (graph X) (ν v) j p := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .nil _
  | head h _ ih =>
    obtain ⟨a,m,rfl,ok,_⟩ := response_index sh read h
    exact .cons m ok.le ih

theorem chain (sh : Shape X) (ha : AdjacentAt X.val u) :
    ((graph X).row u).IsChain (Adj (graph X)) := by
  rcases locate_row X u with he | ⟨r,e⟩
  · change (marks (row X u)).IsChain _
    rw [he]; exact .nil
  rw [graph_row r e, List.isChain_iff_getElem]
  let s := row X u
  intro i hi
  have hi' : i+1 < s.length := by simpa [s] using hi
  have prev : i < s.length := by omega
  have atParent (k : Nat) (hk : k < s.length) :
      ((physical u s).entries[k]?).map Prod.fst = some (s[k].1+1) := by
    rw [entries_physical, List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
  have path := ha _ e i _ _ (atParent i prev) (atParent _ hi')
  rw [entries_physical, ← List.map_take, ← entries_physical] at path
  have read := r.read _ (List.take_prefix (i+1) s)
  rw [get_marks,get_marks]
  refine ⟨(boundary_step s hi').le, ?_⟩
  have hit := response_path sh read path
  rw [letters, List.map_take] at hit
  exact hit

theorem conditionA (sh : Shape X) (ha : Adjacent X.val) : ConditionA (graph X) :=
  fun u => chain sh (ha u)

end R4Adjacent
#print axioms R4Adjacent.walk_iff_route
#print axioms R4Adjacent.response_index
#print axioms R4Adjacent.conditionA
