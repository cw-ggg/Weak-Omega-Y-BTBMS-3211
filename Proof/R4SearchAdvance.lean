import R4SearchShell

/-! A one-copy splice exposes the original donor's first qualifying head. -/
set_option autoImplicit false
namespace WeakE.Cover.Search
open WordPrice LetterBridge
open LetterHeight (Row letters physical survivors Good Legal)

variable {X : Segment} {i j u p x c y D : Nat} {s t P Q : Row} {w β v : List Letter} {a : Letter}

theorem valid_mono (ok : Valid y a) (h : y ≤ x) : Valid x a := by
  cases a using WithBot.recBotCoe with
  | bot => trivial
  | coe p =>
    change (ofLex p).2 = ⊤ ∨ (ofLex p).2 < (x : WithTop Nat)
    change (ofLex p).2 = ⊤ ∨ (ofLex p).2 < (y : WithTop Nat) at ok
    exact ok.imp_right (fun lt => lt.trans_le (WithTop.coe_le_coe.mpr h))

theorem readable_join (q : Readable x Q) (ne : Q ≠ []) (r : Readable y s) (yx : y < x) :
    Readable x (Q ++ survivors s Q) := by
  apply readable_append q ne
  · exact fun h hh => valid_mono (r.good h (List.mem_of_mem_drop hh)) yx.le
  · exact fun h hh => (r.parent h (List.mem_of_mem_drop hh)).trans yx

theorem join_first (h : First s β i) (small : ν (letters Q) < β) :
    ∃ j, ∃ h' : First (Q ++ survivors s Q) β j, Q.length ≤ j ∧
      (Q ++ survivors s Q)[j]'h'.lt = s[i]'h.lt := by
  let k := cursor (letters s) (letters Q)
  have ki : k ≤ i := (cursor_boundary s _ i h.lt).mpr (small.trans_le h.atHead)
  have hlen : (letters Q).length = Q.length := List.length_map _
  have eq : letters (Q ++ survivors s Q) = join (letters s) (letters Q) := by
    simp only [letters, List.map_append, survivors, join, List.map_drop]
  let j := Q.length + (i-k)
  have jl : j < (Q ++ survivors s Q).length := by
    simp only [List.length_append,survivors,List.length_drop]
    change j < Q.length + (s.length-k)
    have := h.lt
    unfold j
    omega
  have pre : ν ((letters (Q ++ survivors s Q)).take j) < β := by
    rw [eq,show j = (letters Q).length + (i-k) by rw [hlen],join_prefix_price]
    rw [show cursor (letters s) (letters Q) + (i-k) = i from Nat.add_sub_of_le ki]
    exact max_lt small h.before
  have atj : β ≤ ν ((letters (Q ++ survivors s Q)).take (j+1)) := by
    rw [eq,show j = (letters Q).length + (i-k) by rw [hlen],
      join_boundary _ _ _ ki (by simpa [letters] using h.lt)]
    exact h.atHead
  refine ⟨j,⟨jl,pre,atj⟩,Nat.le_add_right _ _,?_⟩
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, List.getElem?_append_right
    (show Q.length ≤ j from Nat.le_add_right _ _),survivors,List.getElem?_drop]
  simp only [j,Nat.add_sub_cancel_left, show cursor _ _ + (i-k) = i from Nat.add_sub_of_le ki]

theorem tail_strict (h : Tail X β y c) (ne : y ≠ c) : Route X β y c := by
  rcases h.cases_head with eq | ⟨z,hz,t⟩
  · exact (ne eq).elim
  · exact .head' hz t

/-- A certificate at the joined position with a strictly smaller parent, and
    the original paths untouched. No condition A on a newly formed expression. -/
theorem advance (adj : LocalA X) (rs : Readable y s)
    (e : X.val.columns[y]? = some (physical y s)) (ne : β ≠ []) (path : Route X β y c)
    (small : ν (letters Q) < β) (low : Low D X x c β Q) :
    ∃ j, ∃ h : First (Q ++ survivors s Q) β j, Q.length ≤ j ∧
      ((Q ++ survivors s Q)[j]'h.lt).1 < y ∧ Tail X β ((Q ++ survivors s Q)[j]'h.lt).1 c ∧
      Low D X x c β ((Q ++ survivors s Q).take (j+1)) := by
  obtain ⟨i,hi,tail⟩ := greedy adj rs e ne path
  obtain ⟨j,hj,le,par⟩ := join_first hi small
  refine ⟨j,hj,le,?_,?_,low.extend ?_⟩
  · rw [par]; exact rs.parent _ (List.getElem_mem hi.lt)
  · rwa [par]
  · simpa only [List.take_left] using take_pre (Q ++ survivors s Q) (le.trans (Nat.le_succ j))

#print axioms advance
end WeakE.Cover.Search
