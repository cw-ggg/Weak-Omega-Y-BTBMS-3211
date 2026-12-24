import R4SearchPrice

/-! Greedy heads on physical rows, for arbitrary virtual thresholds. -/
set_option autoImplicit false
namespace WeakE.Cover.Search
open WordPrice LetterBridge Relation
open LetterHeight (Row letters physical)

variable {X : Segment} {i j k u p x c y D : Nat} {s t : Row} {w β : List Letter}

abbrev Route (X : Segment) (w : List Letter) := TransGen (fun i j => Head X i j w)
abbrev Tail (X : Segment) (w : List Letter) := ReflTransGen (fun i j => Head X i j w)

/-- Only adjacent heads in the original expression need to be compared. -/
def LocalA (X : Segment) : Prop :=
  ∀ u (s : Row), Readable u s → X.val.columns[u]? = some (physical u s) →
    ∀ i (hi : i + 1 < s.length), Tail X (ν ((letters s).take (i+1))) s[i].1 s[i+1].1

theorem tail_weaken {v : List Letter} (h : Tail X w i j) (le : v ≤ w) : Tail X v i j := by
  refine ReflTransGen.mono ?_ _ _ h
  rintro a b ⟨l,d,e,f,g,h₁,h₂,h₃,h₄,h₅⟩
  exact ⟨l,d,e,f,g,h₁,h₂,h₃,h₄,le.trans h₅⟩

theorem tail_le (h : Tail X w i j) : j ≤ i := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact h.1.le.trans ih

theorem tail_reach {q : Key D} (h : Tail X (code q) i j) : i = j ∨ Reach X q i j := by
  induction h with
  | refl => exact .inl rfl
  | tail _ h ih =>
    right
    rcases ih with rfl | t
    · exact .one h
    · exact t.trans (.one h)

theorem take_price_mono (s : Row) (h : i ≤ j) (l : j ≤ s.length) :
    ν ((letters s).take i) ≤ ν ((letters s).take j) := by
  have len : j ≤ (letters s).length := by simpa [letters] using l
  rw [← raw_prefix_le_cursor_iff _ _ _ (h.trans len)]
  exact h.trans ((raw_prefix_le_cursor_iff _ _ _ len).mpr le_rfl)

theorem row_index (h : Qualifies s p w) :
    ∃ i, ∃ hi : i < s.length, s[i].1 = p ∧ w ≤ ν ((letters s).take (i+1)) := by
  obtain ⟨t,a,⟨z,rfl⟩,le⟩ := h
  refine ⟨t.length,by simp,?_,?_⟩
  · simp
  · rw [letters, ← List.map_take, show t.length+1 = (t ++ [(p,a)]).length by simp,
      List.take_left, List.map_append]
    exact le

theorem qualifies_take (hi : i < s.length) (le : w ≤ ν ((letters s).take (i+1))) :
    Qualifies (s.take (i+1)) s[i].1 w := by
  refine ⟨s.take i,s[i].2,?_,?_⟩
  · rw [List.take_succ_eq_append_getElem hi]
  · rw [letters, ← List.map_take, List.take_succ_eq_append_getElem hi, List.map_append] at le
    exact le

theorem qualifies_prefix (h : Qualifies s p w) (pre : s <+: t) : Qualifies t p w := by
  obtain ⟨v,a,hv,le⟩ := h
  exact ⟨v,a,hv.trans pre,le⟩

theorem adjacent_tail (adj : LocalA X) (rs : Readable u s)
    (e : X.val.columns[u]? = some (physical u s)) (hi : i < s.length) (hj : j < s.length)
    (ij : i ≤ j) (le : w ≤ ν ((letters s).take (i+1))) : Tail X w s[i].1 s[j].1 := by
  induction j,ij using Nat.le_induction with
  | base => exact .refl
  | succ j ij ih =>
    exact (ih (by omega)).trans (tail_weaken (adj u s rs e j hj)
      (le.trans (take_price_mono s (Nat.succ_le_succ ij) (by omega))))

/-- The index lies just after a prefix of price strictly below `w`. -/
structure First (s : Row) (w : List Letter) (i : Nat) : Prop where
  lt : i < s.length
  before : ν ((letters s).take i) < w
  atHead : w ≤ ν ((letters s).take (i+1))

theorem greedy (adj : LocalA X) (rs : Readable u s)
    (e : X.val.columns[u]? = some (physical u s)) (ne : w ≠ []) (path : Route X w u p) :
    ∃ i, ∃ h : First s w i, Tail X w (s[i]'h.lt).1 p := by
  have strict : ∀ {j}, Route X w u j → j < u := by
    intro j r
    induction r with
    | single h => exact h.1
    | tail _ h ih => exact h.1.trans ih
  rcases path.to_reflTransGen.cases_head with eq | ⟨z,head,tail⟩
  · exact ((strict path).ne eq.symm).elim
  obtain ⟨i,hi,_,le,prev⟩ := first_qualifying rs e head
  obtain ⟨j,hj,par,ok⟩ := row_index ((head_iff rs e).mp head)
  have ij : i ≤ j := le_of_not_gt fun h => (prev _ h).not_ge ok
  have before : ν ((letters s).take i) < w := by
    cases i with
    | zero =>
      obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil ne
      simpa only [List.take_zero,ν,List.foldl_nil] using List.nil_lt_cons a t
    | succ i => exact prev _ (Nat.lt_succ_self _)
  refine ⟨i,⟨hi,before,le⟩,(adjacent_tail adj rs e hi hj ij le).trans ?_⟩
  rwa [par]

#print axioms adjacent_tail
#print axioms greedy
end WeakE.Cover.Search
