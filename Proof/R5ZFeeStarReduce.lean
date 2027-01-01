import R5ZFeeStarRows
/-! 按实际行右加。被消掉的行可以由另一条稍后也被消掉的行承担。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY OY.Projection OmegaY.Normalization.Scale
open OneY.Normalization (push)
variable {α β : Type} [LinearOrder α] [LinearOrder β] {f : α → β}

theorem map_credit (s : StrictMono f) (X Y : List α) :
    credit (X.map f) (Y.map f) = (credit X Y).map f := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    cases Y with
    | nil => simp
    | cons b Y =>
      rw [List.map_cons,List.map_cons,credit,credit]
      simp only [s.lt_iff_lt]
      split
      · rfl
      rw [← List.map_cons,ih,List.map_cons]

theorem map_reduce (s : StrictMono f) (X : List α) :
    reduce (X.map f) = (reduce X).map f := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    rw [List.map_cons,reduce,reduce,ih,← map_credit s];rfl

theorem map_debit (s : StrictMono f) (X Y : List α) :
    debit (X.map f) (Y.map f) = (debit X Y).map f := by
  induction X generalizing Y with
  | nil => rfl
  | cons a X ih =>
    cases Y with
    | nil => rfl
    | cons b Y =>
      rw [List.map_cons,List.map_cons,debit,debit]
      simp only [s.injective.eq_iff]
      split
      · exact ih _
      rfl

theorem maximum_head {a : α} {Y : List α} (u : a ∈ Y) :
    ∃ c T, reduce Y = c::T ∧ a ≤ c := by
  induction Y with
  | nil => contradiction
  | cons b Y ih =>
    rw [reduce]
    rcases List.mem_cons.mp u with rfl|u
    · cases reduce Y with
      | nil => exact ⟨_,_,rfl,le_rfl⟩
      | cons c Q =>
        rw [credit]
        split
        · next z => exact ⟨_,_,rfl,z.le⟩
        exact ⟨_,_,rfl,le_rfl⟩
    obtain ⟨c,T,t,k⟩ := ih u
    rw [t,credit]
    split
    · exact ⟨_,_,rfl,k⟩
    next z => exact ⟨_,_,rfl,k.trans (le_of_not_gt z)⟩

theorem absorbed {X Y : List α} (k : ∀ a ∈ X, ∃ b ∈ Y, a < b) :
    reduce (X ++ Y) = reduce Y := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    obtain ⟨b,u,l⟩ := k a List.mem_cons_self
    obtain ⟨c,T,e,v⟩ := maximum_head u
    rw [List.cons_append,reduce,ih (fun _ y => k _ (List.mem_cons_of_mem _ y)),e,
      credit,if_pos (l.trans_le v)]

/-- 逐行删去所有后面有更高实付的组。 -/
theorem filter_reduce {L : List Row} (ord : L.Pairwise Asc) (r : Row → List α)
    (keep : Row → Bool)
    (k : ∀ a ∈ L, keep a ≠ true → ∀ u ∈ r a, ∃ b ∈ L, Asc a b ∧ ∃ v ∈ r b, u < v) :
    reduce (L.flatMap r) = reduce ((L.filter keep).flatMap r) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨l,o⟩ := List.pairwise_cons.mp ord
    have t := ih o (by
      intro b w e u y
      obtain ⟨c,m,p,z⟩ := k b (List.mem_cons_of_mem a w) e u y
      rcases List.mem_cons.mp m with rfl|m
      · exact (lt_asymm p (l _ w)).elim
      exact ⟨_,m,p,z⟩)
    rw [List.filter_cons,List.flatMap_cons]
    split
    · rw [List.flatMap_cons,reduce_split,reduce_split,t]
    next e =>
      refine Eq.trans (absorbed ?_) t
      intro u y
      obtain ⟨c,m,p,v,w,z⟩ := k a List.mem_cons_self e u y
      rcases List.mem_cons.mp m with rfl|m
      · exact (lt_irrefl _ p).elim
      exact ⟨v,List.mem_flatMap.mpr ⟨c,m,w⟩,z⟩

abbrev Ledger (α : Type) := Row → List (Letter α)

def tagged (R : Ledger α) (a : Row) := (R a).map (mark a.2)

def rate (R : Ledger α) (L : List Row) : Bill.Rate α := fun n i =>
  match L[n]? with
  | none => []
  | some a => R (a.1,i)

omit [LinearOrder α] in
theorem raw_eq (R : Ledger α) (L : List Row) :
    Bill.raw (rate R L) 0 (L.map Prod.snd) = L.flatMap (tagged R) := by
  suffices ∀ (n : ℕ) (r : Bill.Rate α), (∀ i, r (n+i) = rate R L i) →
      Bill.raw r n (L.map Prod.snd) = L.flatMap (tagged R) from this 0 _ (by simp)
  induction L with
  | nil => intros; rfl
  | cons a L ih =>
    intro n r h
    rw [List.map_cons,Bill.raw_cons,List.flatMap_cons,ih (n+1) r (by
      intro i
      rw [show n+1+i = n+(i+1) by omega,h]
      funext j; simp [rate])]
    rw [show r n = rate R (a::L) 0 from h 0];rfl

omit [LinearOrder α] in
theorem native (A : Table) (x : ℕ) (R : Ledger α) :
    Bill.raw (rate R (rows A x)) 0 (parents A x) = (rows A x).flatMap (tagged R) := by
  rw [← rows_parents,raw_eq]

def letter (f : α → β) (a : Letter α) : Letter β := toLex ((ofLex a).1,f (ofLex a).2)

def shift (q d : ℕ) (f : α → β) (a : Slot α) : Slot β :=
  mark (push q d (ofLex a).1) (letter f (ofLex a).2)

theorem letter_strict (s : StrictMono f) : StrictMono (letter f) := by
  intro a b e
  apply Prod.Lex.lt_iff.mpr
  exact (Prod.Lex.lt_iff.mp e).imp_right (fun h => ⟨h.1,s h.2⟩)

theorem shift_strict (q d : ℕ) (s : StrictMono f) : StrictMono (shift q d f) := by
  intro a b e
  apply Prod.Lex.lt_iff.mpr
  exact (Prod.Lex.lt_iff.mp e).imp (fun y => pushMono q d y)
    (fun h => ⟨congrArg (push q d) h.1,letter_strict s h.2⟩)
end R5Z.Failure.FeeStar
