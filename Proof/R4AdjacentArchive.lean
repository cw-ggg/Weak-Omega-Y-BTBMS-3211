import R4AdjacentSearch
import R4ValidityShift

/-! Restrict the archive's actual condition A to outer rows and translate its
    fixed query to `Raw.retain`. Use the shared validity encoding throughout. -/
set_option autoImplicit false
namespace R4Adjacent.Archive
open BTBMS BTBMS.Scan TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Validity
open WeakE.Cover (Shape)
open WeakE.Cover.Search (LocalA)

def outer (u : Nat) : ColAddr := ⟨[],u⟩

@[simp] theorem outer_col (E : Forest) (u : Nat) : E.colAt (outer u) = E.cols[u]? := rfl
@[simp] theorem outer_num (u : Nat) : (outer u).num 0 = u := by simp [outer,ColAddr.num]

theorem outer_keys {E : Forest} {u : Nat} {C : Column} (e : E.cols[u]? = some C) :
    actualKeys E (outer u) = (keys u C).map (WithTop.some : Key → WithTop Key) := by
  simp [actualKeys, e, keys, List.map_map, Function.comp_def]

/-- Equality of the actual responses, including simultaneous exhaustion.
    The archive uses a reduced query with an extra outer `WithTop` wrapper. -/
theorem outer_resp {E : Forest} {u t : Nat} {C D : Column} (e : E.cols[u]? = some C)
    (d : E.cols[t]? = some D) (le : t ≤ u) (i : Nat) :
    ((retain (t+1) (u-t) (col D).entries ((col C).entries.take i))[0]?).map Prod.fst =
      (resp E (actualKeys E) (outer t) (cutQuery (actualKeys E (outer u)) i)).map Nat.succ := by
  rw [resp, outer_col, d, Option.getD_some, cutQuery, cursor_nu, outer_keys d, outer_keys e,
    ← List.map_take, cursor_map WithTop.coe_strictMono, ← cursor_eq_scanCount]
  rw [entries,entries,← List.map_take,retain_eq le,List.getElem?_map,List.getElem?_drop,Nat.add_zero]
  have kt : keys u (C.take i) = (keys u C).take i := List.map_take
  rw [kt,Option.map_map,Option.map_map]; rfl

theorem outer_edge {E : Forest} {u t p i : Nat} {C : Column} (e : E.cols[u]? = some C) :
    Edge E (actualKeys E) (outer u) (cutQuery (actualKeys E (outer u)) i) t p ↔
    Response (enc E) u ((col C).entries.take i) t p := by
  constructor
  · rintro ⟨o,vis,hit⟩
    simp [outer,ColAddr.resolve,ColAddr.resolveAux] at vis
    obtain ⟨lt,rfl⟩ := vis
    have ht : t < E.cols.length := lt.trans (List.getElem?_eq_some_iff.mp e).choose
    have d := List.getElem?_eq_getElem ht
    refine ⟨lt,col E.cols[t],by rw [columns,List.getElem?_map,d]; rfl,?_⟩
    rw [outer_resp e d lt.le]
    exact congrArg (Option.map Nat.succ) hit
  · rintro ⟨lt,D,d,eq⟩
    rw [columns, List.getElem?_map] at d
    obtain ⟨D',hd,rfl⟩ := Option.map_eq_some_iff.mp d
    rw [outer_resp e hd lt.le] at eq
    obtain ⟨q,hq,h⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨outer t,by simp [outer,ColAddr.resolve,ColAddr.resolveAux,lt],(Nat.succ.inj h) ▸ hq⟩

/-- Direct conversion of archive condition A. No shape or closure hypothesis. -/
theorem adjacent_of_condA {E : Forest} (ha : CondA E) : Adjacent (enc E) := by
  intro u C e i p q h₁ h₂
  rw [columns, List.getElem?_map] at e
  obtain ⟨D,d,rfl⟩ := Option.map_eq_some_iff.mp e
  have get (k v : Nat) (h : ((col D).entries[k]?).map Prod.fst = some (v+1)) :
      (parents E (outer u))[k]? = some v := by
    rw [entries, List.getElem?_map, Option.map_map] at h
    obtain ⟨x,hx,eq⟩ := Option.map_eq_some_iff.mp h
    rw [parents,outer_col,d,Option.getD_some,List.getElem?_map,hx]
    exact congrArg some (Nat.succ.inj eq)
  have vis : outer u ∈ E.colAddrs := (Tree.mem_colAddrs_iff ..).mpr (by simp [d])
  have path := ha _ vis _ q (get _ q h₂)
  rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel, get _ p h₁, Option.getD_some] at path
  exact Relation.ReflTransGen.mono (fun _ _ h => (outer_edge d).mp h) _ _ path

theorem adjacent_of_std {E : Forest} (hs : IsStd E) : Adjacent (enc E) :=
  adjacent_of_condA (Closure.std_inL hs).2.2.2.1

theorem local_of_std {X : WeakE.Segment} (sh : Shape X) {E : Forest}
    (hs : IsStd E) (eq : enc E = X.val) : LocalA X :=
  search_local sh (eq ▸ adjacent_of_std hs)

/-- This interface uses only the forward implication of the shared translation. -/
theorem search_of_generated_iff
    (transfer : ∀ x : TBMS.Native.Expr, Generated x ↔ ∃ E, IsStd E ∧ enc E = x) :
    ∀ X : WeakE.Segment, Shape X → LocalA X := by
  intro X sh
  obtain ⟨_,hs,eq⟩ := (transfer X.val).mp X.property.1
  exact local_of_std sh hs eq

end R4Adjacent.Archive
#print axioms R4Adjacent.Archive.outer_resp
#print axioms R4Adjacent.Archive.outer_edge
#print axioms R4Adjacent.Archive.adjacent_of_condA
#print axioms R4Adjacent.Archive.adjacent_of_std
#print axioms R4Adjacent.Archive.local_of_std
#print axioms R4Adjacent.Archive.search_of_generated_iff
