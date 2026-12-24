import R5KRankSupport

/-! Query barrier (Lemma 4.2, key version). The threshold is chosen only among
keys of this finite forest. No minimal positive key of a larger order is needed. -/
set_option autoImplicit false
namespace R5KRank
open BTBMS BTBMS.Scan BTBMS.Closure R4Forest

section Cursor
variable {α : Type} [LinearOrder α]

theorem long_read (xs : List α) (z : α) {n : Nat} (len : xs.length ≤ n)
    {y : α} (hy : xs[cursor xs (List.replicate n z)]? = some y) : z < y := by
  induction xs generalizing n with
  | nil => cases hy
  | cons x xs ih =>
    cases n with
    | zero => simp at len
    | succ n =>
      rcases lt_trichotomy x z with lt | rfl | gt
      · rw [List.replicate_succ,cursor,if_pos lt,List.getElem?_cons_succ] at hy
        exact ih (n := n+1) (by simp at len; omega) hy
      · rw [List.replicate_succ,cursor,if_neg (lt_irrefl _),if_pos rfl,List.getElem?_cons_succ] at hy
        exact ih (n := n) (by simpa using len) hy
      · have first := cursor_singleton_of_lt x (List.replicate (n+1) z)
          (fun u hu => (List.eq_of_mem_replicate hu).symm ▸ gt)
        have stop := cursor_append_of_lt xs (first.trans_lt Nat.zero_lt_one)
        rw [show x :: xs = [x] ++ xs from rfl, stop, first] at hy
        cases hy; exact gt

theorem repeat_lt {xs : List α} {i : Nat} {x z : α} (hx : xs[i]? = some x)
    (h : z < x) (n : Nat) : List.replicate n z < cutQuery xs (i+1) := by
  have mem : x ∈ xs.take (i+1) := List.mem_of_getElem? (i := i) (by
    rw [List.getElem?_take, if_pos (Nat.lt_succ_self _),hx])
  unfold cutQuery
  generalize xs.take (i+1) = ys at mem ⊢
  cases ys with
  | nil => cases mem
  | cons y ys =>
    obtain ⟨u,us,eq,le,maximal⟩ := nu_head y ys
    have zu : z < u := h.trans_le (by rcases List.mem_cons.mp mem with rfl | h'; exact le; exact maximal x h')
    rw [eq]
    cases n with
    | zero => exact List.nil_lt_cons _ _
    | succ n => rw [List.replicate_succ]; exact List.cons_lt_cons_iff.mpr (.inl zu)
end Cursor

def letter (E : Forest) (e : EntryAddr) : WithTop Key :=
  ↑(relKey (e.col.num 0) ((E.heightAt e).getD Tree.empty))

def width (E : Forest) : Nat := E.colAddrs.toFinset.sup (fun c => (parents E c).length)

variable {E : Forest} {e : EntryAddr} {c : ColAddr} {q i : Nat}

theorem located (h : (parents E c)[i]? = some q) :
    (⟨c,i⟩ : EntryAddr) ∈ E.entryAddrs ∧ (actualKeys E c)[i]? = some (letter E ⟨c,i⟩) := by
  rw [parents_getElem?,Option.map_eq_some_iff] at h
  obtain ⟨x,hx,_⟩ := h
  obtain ⟨col,hc,hi⟩ := Tree.colAt_of_entryAt hx
  exact ⟨(Tree.mem_entryAddrs_iff ..).mpr (by rw [hx]; rfl),by
    simp only [actualKeys,hc,Option.getD_some,List.getElem?_map,hi,letter,Tree.heightAt,hx]; rfl⟩

theorem return_lt (src : InL E) (inside : e.Contains c)
    (h : (parents E c)[i]? = some (e.col.num 0)) : letter E ⟨c,i⟩ < letter E e := by
  have he := mem_entryAddrs_of_contains (mem_colAddrs_of_parents h) inside
  have mem := (located h).1
  rw [parents_getElem?,Option.map_eq_some_iff] at h
  obtain ⟨⟨p,H⟩,hp,eq⟩ := h
  change p = e.col.num 0 at eq
  subst p
  exact WithTop.coe_lt_coe.mpr (src.2.2.2.2 _ he _ mem (isOwnerReturn_of_parent inside hp))

private theorem last_return (src : InL E) (inside : e.Contains c) (z : WithTop Key)
    (below : ∀ v ∈ E.entryAddrs, letter E v < letter E e → letter E v ≤ z)
    (h : (parents E c)[i]? = some (e.col.num 0)) :
    i ≠ cursor (actualKeys E c) (List.replicate (width E) z) := by
  rintro rfl
  have len : (actualKeys E c).length ≤ width E := by
    have m := mem_colAddrs_of_parents h
    have mx : (parents E c).length ≤ width E := Finset.le_sup (f := fun o => (parents E o).length)
      (List.mem_toFinset.mpr m)
    simpa [actualKeys,parents] using mx
  exact (below _ (located h).1 (return_lt src inside h)).not_gt (long_read _ z len (located h).2)

/-- A query sent from inside an attached height to its host only uses keys
strictly below the containing key. Here `i` is any consumed slot, not just the last. -/
theorem query_barrier (F : Exit) (inside : e.Contains F.c)
    (path : F.reaches F.m (e.col.num 0)) (hi : i ≤ F.k) : letter F.E ⟨F.c,i⟩ < letter F.E e := by
  let E := F.E
  have len := (List.getElem?_eq_some_iff.mp F.before).1
  have slot := List.getElem?_eq_getElem (lt_of_le_of_lt hi len)
  obtain ⟨mem,read⟩ := located slot
  obtain ⟨H,hH,ne⟩ := height_ne_of_contains (e := ⟨F.c,i⟩) inside ((Tree.mem_entryAddrs_iff ..).mp mem)
  have low : ∃ z, z < letter E e ∧ ∀ v ∈ E.entryAddrs, letter E v < letter E e → letter E v ≤ z := by
    let s := E.entryAddrs.toFinset.filter fun v => letter E v < letter E e
    by_cases some : s.Nonempty
    · obtain ⟨v,hv,maximal⟩ := Finset.exists_max_image s (letter E) some
      exact ⟨_,(Finset.mem_filter.mp hv).2,fun w hw lt =>
        maximal w (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw,lt⟩)⟩
    · refine ⟨↑(Tree.empty : Key),?_,fun v hv lt =>
        (some ⟨v, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv,lt⟩⟩).elim⟩
      rw [letter,hH,Option.getD_some]
      exact WithTop.coe_lt_coe.mpr (relKey_empty_lt (a := 0) (Forest.empty_lt ne))
  obtain ⟨z,lt,below⟩ := low
  by_contra! fails
  let W := List.replicate (width E) z
  have hw : Noninc W := List.pairwise_replicate.mpr (Or.inr le_rfl)
  have small : W ≤ cutQuery (actualKeys E F.c) (i+1) := (repeat_lt read (lt.trans_le fails) _).le
  have toLast := row_path F.src hw hi slot F.before (fun _ => small)
  have journey := toLast.trans (path_nesting_path F.src.1 F.src.2.2.2.1 F.c hw
    (cutQuery_noninc _ _) (small.trans (cutQuery_mono _ (Nat.succ_le_succ hi))) path)
  rcases Relation.ReflTransGen.cases_tail journey with eq | ⟨x,_,edge⟩
  · have h : (parents E F.c)[i]? = some (e.col.num 0) := by rw [eq]; exact slot
    exact fails.not_gt (return_lt F.src inside h)
  · have ltHost := edge_lt F.src.1 edge
    obtain ⟨o,ho,reply⟩ := edge
    rw [Scan.resp_eq_parents] at reply
    exact last_return F.src (EntryAddr.contains_of_resolve inside ho ltHost) z below reply rfl

end R5KRank
