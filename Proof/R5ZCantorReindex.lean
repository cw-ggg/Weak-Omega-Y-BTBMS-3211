import R5ZCantorPositions
import R5ZCantorQueryIdentity
/-! Dense numbering ignores an increasing substitution. Refill uses the same position. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Cantor.Queries.Reletter
variable {α β γ : Type} [LinearOrder α] {N : Names α} {M : Names β}
variable {xs : List α} {ys : List β} {C : Codec α} {D : Codec β}
variable {f : α → Option β} {x : α}

theorem refill (p : D.Correct M) (k : xs.mapM f = some ys) (h : x ∈ xs) :
    (indexTo D xs x).bind (D.high ys) = f x := by
  obtain ⟨y,m,e⟩ := Table.column (Table.map_iff.mp k) (List.getElem?_idxOf h)
  rw [indexed_tag _ h,Option.bind_some,Codec.high,p.index,Option.bind_some,m,e]

theorem restore (p : C.Correct N) (h : x ∈ xs) :
    (C.low xs x).bind (C.high xs) = some x :=
  refill p (f:=some) (list_id fun _ _ => rfl) h

theorem same_index [LinearOrder β] (t : Table.Valid M.score ys) (k : xs.mapM f = some ys)
    (h : x ∈ xs) (A : Codec γ) : (f x).bind (indexTo A ys) = indexTo A xs x := by
  obtain ⟨y,m,e⟩ := Table.column (Table.map_iff.mp k) (List.getElem?_idxOf h)
  rw [indexed_tag _ h,e,Option.bind_some,indexTo,(Table.lookup t.order).mpr m,Option.map_some]

theorem target [LinearOrder β] (q : D.Ready M) (v : Table.Valid N.score xs) (h : On N M f xs)
    (k : xs.mapM f = some ys) : Table.Valid M.score ys := by
  have fld : ∀ y ∈ ys, Fixed M y := by
    intro y n
    obtain ⟨x,m,i⟩ := Table.memberRight (Table.map_iff.mp k) n
    exact h.target m i
  have inc : Named.Rising f xs := by
    intro x m y n s a b e r
    have t := h.lt _ m _ n ((v.rank _ m _ n).mp s) _ _ e r
    exact of_decide_eq_true ((q.lt _ _ (h.target m e) (h.target n r)).mpr t)
  exact ⟨inc.target v.order (Table.map_iff.mp k),fld,fun x l y r => by simpa using q.lt x y (fld x l) (fld y r)⟩

theorem move_low (p : C.Correct N) (D : Codec β) (h : x ∈ xs) :
    (C.low xs x).bind (C.moveSmall D) = indexTo D xs x := by
  change (indexTo C xs x).bind _ = _
  rw [indexed_tag _ h,indexed_tag _ h,Option.bind_some,p.move_tag]

theorem common (p : C.Ready N) (xs ys : List α) (h : ∀ x ∈ xs ++ ys, Fixed N x) :
    ∃ w, Table.Valid N.score w ∧ xs ⊆ w ∧ ys ⊆ w := by
  let l := (xs ++ ys).insertionSort (· ≤ ·)
  have a : l.dedup.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort _ _).sublist (List.dedup_sublist l)
  have k : ∀ x, x ∈ l.dedup ↔ x ∈ xs ++ ys := by simp [l]
  have u : ∀ x ∈ l.dedup, Fixed N x := fun _ m => h _ ((k _).mp m)
  refine ⟨l.dedup,⟨List.Pairwise.imp₂ (fun _ _ i j => lt_of_le_of_ne i j) a (List.nodup_dedup l),u,?_⟩,
    fun _ m => (k _).mpr (List.mem_append_left _ m),fun _ m => (k _).mpr (List.mem_append_right _ m)⟩
  intro x i y j
  simpa using p.lt x y (u x i) (u y j)
end R5Z.Cantor.Queries.Reletter
