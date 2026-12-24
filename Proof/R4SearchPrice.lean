import LetterBridge

/-! All requests are taken from the original expression, including those ending at the cut. -/
set_option autoImplicit false
namespace WeakE.Cover.Search
open WordPrice LetterBridge
open LetterHeight (Row letters)

variable {D x c p : Nat} {X : Segment} {β R : List Letter} {q : Key D} {a : Letter}

def Request (X : Segment) (x c : Nat) (β : List Letter) (p : Nat) (q : Key D) : Prop :=
  c ≤ p ∧ Bounded q p ∧ code q < β ∧ Reach X q x p

def requests (D : Nat) (X : Segment) (x c : Nat) (β : List Letter) : Set (Nat × Key D) :=
  {r | Request X x c β r.1 r.2}

theorem finite_requests (D : Nat) (X : Segment) (x c : Nat) (β : List Letter) :
    (requests D X x c β).Finite := by
  let labels : Set (WithTop Nat) := insert ⊤ (WithTop.some '' Set.Iio x)
  have hf : labels.Finite := ((Set.finite_Iio x).image WithTop.some).insert _
  have keys : {q : Key D | ∀ i, q i ∈ labels}.Finite :=
    Set.Finite.pi' (t := fun _ : Fin (D+1) => labels) (fun _ => hf)
  apply ((Set.finite_Iio x).prod keys).subset
  rintro ⟨p,q⟩ ⟨_,bd,_,path⟩
  refine ⟨path.lt, fun i => ?_⟩
  by_cases h : q i = ⊤
  · exact .inl h
  obtain ⟨v,he⟩ := WithTop.ne_top_iff_exists.mp h
  exact .inr ⟨v,(bd.2 i v he.symm).trans_lt path.lt,he⟩

theorem code_valid (bd : Bounded q p) (lt : p < x) : ∀ z ∈ code q, Valid x z := by
  intro z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  change q i = ⊤ ∨ q i < (x : WithTop Nat)
  by_cases h : q i = ⊤
  · exact .inl h
  obtain ⟨v,he⟩ := WithTop.ne_top_iff_exists.mp h
  exact .inr (he.symm.trans_lt (WithTop.coe_lt_coe.mpr ((bd.2 i v he.symm).trans_lt lt)))

theorem push_valid (ok : ∀ z ∈ R, Valid x z) (ha : Valid x a) :
    ∀ z ∈ push R a, Valid x z := by
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · exact ok z ((List.takeWhile_sublist _).subset h)
  · exact (List.mem_singleton.mp h).symm ▸ ha

theorem price_valid (ok : ∀ z ∈ R, Valid x z) : ∀ z ∈ ν R, Valid x z := by
  induction R using List.reverseRecOn with
  | nil => simp [ν]
  | append_singleton R z ih =>
    rw [ν, List.foldl_append]
    exact push_valid (ih (fun a h => ok a (by simp [h]))) (ok z (by simp))

theorem good_price {s : Row} (good : LetterHeight.Good x s) :
    ∀ z ∈ ν (letters s), Valid x z := by
  apply price_valid
  intro z hz
  obtain ⟨h,m,rfl⟩ := List.mem_map.mp hz
  exact good _ m

/-- The chosen price is a strict upper bound even for the maximum request. -/
theorem choose_price (D : Nat) (ctrl : Control X x c β) (lt : R < β)
    (desc : Desc R) (ok : ∀ z ∈ R, Valid x z) :
    ∃ δ : List Letter, R < δ ∧ δ < β ∧ Desc δ ∧ (∀ z ∈ δ, Valid x z) ∧
      ∀ p (q : Key D), Request X x c β p q → code q < δ := by
  let U := (fun r : Nat × Key D => code r.2) '' requests D X x c β
  have fin : U.Finite := (finite_requests D X x c β).image _
  obtain ⟨M,hM,hm⟩ := (fin.insert R).exists_maximalFor id _ ⟨R,Set.mem_insert _ _⟩
  have maxM : ∀ t ∈ insert R U, t ≤ M := by
    intro t ht
    exact le_of_not_gt fun h => h.not_ge (hm ht h.le)
  have data : M < β ∧ Desc M ∧ ∀ z ∈ M, Valid x z := by
    rcases hM with rfl | ⟨⟨p,q⟩,⟨_,bd,h,path⟩,rfl⟩
    · exact ⟨lt,desc,ok⟩
    · exact ⟨h,code_desc _,code_valid bd path.lt⟩
  have hn := ctrl.2.2.1
  have last : ⊥ < β.getLast hn := bot_lt_iff_ne_bot.mpr (ctrl.2.1 _ (List.getLast_mem hn)).1
  obtain ⟨lo,hi⟩ := between_min (fun _ => bot_le) ctrl.1 hn last data.1
  refine ⟨push M ⊥,(maxM R (Set.mem_insert _ _)).trans_lt lo,hi,desc_push data.2.1 _,
    push_valid data.2.2 trivial,fun p q h => ?_⟩
  exact (maxM _ (.inr ⟨(p,q),h,rfl⟩)).trans_lt lo

theorem choose_tail (D : Nat) (ctrl : Control X x c β) (lt : R < β)
    (hi : β ≤ push R a) (desc : Desc R) (ok : ∀ z ∈ R, Valid x z) :
    ∃ v : List Letter, v ≠ [] ∧ Desc v ∧ (∀ z ∈ v, z < a ∧ Valid x z) ∧
      v.foldl push R < β ∧ ∀ p (q : Key D), Request X x c β p q → code q < v.foldl push R := by
  obtain ⟨δ,lo,hδ,dδ,oδ,all⟩ := choose_price D ctrl lt desc ok
  obtain ⟨v,ne,d,s,small,e⟩ := exists_tail dδ lo (hδ.trans_le hi)
  exact ⟨v,ne,d,fun z hz => ⟨small z hz,oδ z (s.subset hz)⟩,e.trans_lt hδ, e.symm ▸ all⟩

#print axioms finite_requests
#print axioms choose_price
#print axioms choose_tail
end WeakE.Cover.Search
