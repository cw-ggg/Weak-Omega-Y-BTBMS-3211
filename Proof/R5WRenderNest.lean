import R5WRenderKeys
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WRender
open R5WInternal R5WCode TBMS.Native Encodable Denumerable OneY.PairPTO.ACA
open R5WKeys (column expr Token Tape spool spool_cells traverse traverse_eq tape)
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)
  {m : ℕ} (D : Decoder m) {f g h a b : Raw.Func}

def Contains (v w : N) := ∃ k < len R v, get R v k = w

def Includes (v w : N) := ∀ k < len R w, Contains R v (get R w k)

def Nest (x : N) :=
  (∀ i < len R x, Includes R (expr R x) (column R (get R x i))) ∧
  (∀ i < len R x, let w := get R x i
    Contains R (column R x) (R.pair (R.S R.one) (R.left w)) ∧ Includes R (column R x) (expr R (R.right w))) ∧
  (∀ i < len R (expr R x), R.left (get R (expr R x) i) = R.S R.one ∨ R.right (get R (expr R x) i) = R.zero) ∧
  (∀ i < len R (column R x), R.left (get R (column R x) i) = R.S R.one ∨ R.right (get R (column R x) i) = R.zero)

theorem contains_pr : Reads (fun A => Contains A) := by
  intro f g p q
  refine (((get_pr (p.comp Raw.PR.id.left) Raw.PR.id.right).eq (q.comp Raw.PR.id.left)).exBound
    (len_pr p)).of_iff ?_
  intro M _ _ V B z
  simp only [Contains,B.left_pair,B.right_pair]

theorem includes_pr : Reads (fun A => Includes A) := by
  intro f g p q
  refine ((contains_pr (p.comp Raw.PR.id.left) (get_pr (q.comp Raw.PR.id.left) Raw.PR.id.right)).allBound
    (len_pr q)).of_iff ?_
  intro M _ _ V B z
  simp only [Includes,B.left_pair,B.right_pair]

theorem word_pr : Raw.PR expr := compute_pr _ _
theorem col_pr : Raw.PR column := compute_pr _ _

theorem nest_pr (p : Raw.PR f) : Raw.PRPred (fun A z => Nest A (f A z)) := by
  have x := p.comp Raw.PR.id.left
  have w := get_pr x Raw.PR.id.right
  have u := get_pr (word_pr.comp x) Raw.PR.id.right
  have v := get_pr (col_pr.comp x) Raw.PR.id.right
  have two := Raw.PR.zero.succ.succ
  have r := (includes_pr (word_pr.comp x) (col_pr.comp w)).allBound (len_pr p)
  have s := ((contains_pr (col_pr.comp x) (two.pair w.left)).and
    (includes_pr (col_pr.comp x) (word_pr.comp w.right))).allBound (len_pr p)
  have a := ((u.left.eq two).or (u.right.eq Raw.PR.zero)).allBound (len_pr (word_pr.comp p))
  have b := ((v.left.eq two).or (v.right.eq Raw.PR.zero)).allBound (len_pr (col_pr.comp p))
  refine (r.and (s.and (a.and b))).of_iff ?_
  intro M _ _ V B z
  simp only [Nest,B.left_pair,B.right_pair,RawModel.one]

theorem at_spool (s : Tape) {k : ℕ} (h : k < len StdM (spool s)) :
    ∃ w ∈ s, get StdM (spool s) k = encode w := by
  rw [len_std,spool_cells,List.length_map] at h
  exact ⟨_,List.getElem_mem h,by rw [get_std,spool_cells,List.getD_eq_getElem?_getD,List.getElem?_map ,List.getElem?_eq_getElem h];rfl⟩

theorem contains_std {s : Tape} {w : Token} (h : w ∈ s) : Contains StdM (spool s) (encode w) := by
  obtain ⟨k,l,e⟩ := List.mem_iff_getElem.mp h
  exact ⟨k,by rw [len_std,spool_cells,List.length_map];exact l,by
    rw [get_std,spool_cells,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem l,e];rfl⟩

theorem includes_std {s t : Tape} (h : t ⊆ s) : Includes StdM (spool s) (spool t) := by
  intro i l
  obtain ⟨w,u,e⟩ := at_spool _ l
  rw [e];exact contains_std (h u)

theorem plain_std {s : Tape} (h : ∀ w ∈ s, w.1 = 2 ∨ w.2 = 0) (i : ℕ) (l : i < len StdM (spool s)) :
    StdM.left (get StdM (spool s) i) = StdM.S StdM.one ∨ StdM.right (get StdM (spool s) i) = StdM.zero := by
  obtain ⟨w,p,e⟩ := at_spool _ l
  rw [e,show encode w = StdM.pair w.1 w.2 from rfl,StdM.left_pair,StdM.right_pair];exact h _ p

theorem nest_std (x : ℕ) : Nest StdM x := by
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨e,rfl⟩ : ∃ e : Expr, encode e = x := ⟨_,encode_ofNat _⟩
    rw [len_expr];intro i h
    rw [get_expr _ _ h,expr,column,compute_std,compute_std,ofNat_encode,ofNat_encode,traverse_eq]
    apply includes_std
    intro w hw
    exact List.mem_flatMap.mpr ⟨_,List.getElem_mem h,by simp [hw]⟩
  · obtain ⟨c,rfl⟩ : ∃ c : Column, encode c = x := ⟨_,encode_ofNat _⟩
    rw [len_col];intro i h
    rw [get_col _ _ h,column,compute_std,ofNat_encode]
    let e := c.entries[i]
    change Contains _ _ (StdM.pair 2 (StdM.left (StdM.pair e.1 (encode e.2)))) ∧
      Includes _ _ (expr StdM (StdM.right (StdM.pair e.1 (encode e.2))))
    rw [StdM.left_pair,StdM.right_pair,expr,compute_std,ofNat_encode]
    refine ⟨contains_std (w := (2,e.1)) ?_,includes_std ?_⟩
    · exact List.mem_flatMap.mpr ⟨e,List.getElem_mem h,by simp⟩
    intro w hw
    exact List.mem_flatMap.mpr ⟨e,List.getElem_mem h,by simp [hw]⟩
  · simp only [expr,compute_std];exact plain_std (R5WKeys.plain_traverse _)
  simp only [column,compute_std]
  apply plain_std
  intro w h
  obtain ⟨e,_,q⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at q
  rcases q with rfl|q|rfl
  · exact .inl rfl
  · exact R5WKeys.plain_traverse _ _ q
  exact .inr rfl
end
end R5WRender
