import R5TriFrameRead

namespace R5TriFrame
open OmegaY YNext YNext.TreeBook IBLP IBLP.WF030 IBLP.Shift
open scoped Classical
noncomputable section
variable {K x y z d n i j m p q v c Q P h : ℕ} {F : Frame} {X Y : Diagram} {M : Marks}
variable {r : Line}

theorem split_last (ne : 0 < X.length) : ∃ W r, X = W ++ [r] :=
  ⟨X.dropLast,X.getLast (List.ne_nil_of_length_pos ne),(List.dropLast_append_getLast _).symm⟩

theorem reserve (h : ThreeRun X q p) (n : ℕ) :
    ∃ Y, ∃ v :  ℕ → ℕ, IBLP.Path X Y ∧ Kept X Y p ∧ v 0 = q ∧ v 1 = p ∧
      (∀ i, i < n+2 → Qedge Y (v i) (v (i+1))) ∧ v (n+2) = Y.length := by
  let Z := expand X (n+1)
  let v : ℕ → ℕ := fun i => match i with
    | 0 => q
    | i+1 => site X i p
  have pre : X.dropLast <+: Z := (h.atBlock n).retained
  have pp : p ≤ X.dropLast.length := by
    have a := (sound030.ofPath h.std).rows.top (
      ((Nat.zero_lt_of_lt h.edge.lt).trans_le h.edge.bound))
    have l := a.pivotLt
    rw [h.pivot] at l
    rw [List.length_dropLast];omega
  have e : Track Z v (n+2) := by
    constructor
    intro i l
    cases i with
    | zero => exact (h.edge.initial (List.dropLast_prefix _) pp).lift pre
    | succ j => exact h.run (by omega : j < n+1)
  let Y := Z.take (v (n+2))
  have sub : Y <+: Z := List.take_prefix _ _
  have len : Y.length = v (n+2) := List.length_take.trans
    (min_eq_left (e.edge (n+1) (by omega)).bound)
  have t : p ≤ Y.length := (e.le (i:=1) (by omega) le_rfl).trans_eq len.symm
  have a : IBLP.Path X Z := by
    have a := IBLP.Path.single X (n+2) ((sound030.ofPath h.std).always _)
    rw [expand_op h.positive] at a
    exact a
  refine ⟨Y,v,a.trans (IBLP.Path.ofPrefix sub),⟨t,?_⟩,rfl,rfl,(e.trim sub len.ge).edge,len.symm⟩
  intro i l u
  rw [←lineInitial sub (u.trans t) l,lineInitial pre (u.trans pp) l,
    lineInitial (List.dropLast_prefix X) (u.trans pp) l]

theorem load (_p : IBLP.Path IBLP.D X) (w : Full K F X) (m : ℕ) (hm : 2 ≤ m) :
    ∃ Y, IBLP.Path X Y ∧ Work K F Y m := by
  obtain ⟨M,a,h,t⟩ := w
  obtain ⟨W,r,rfl⟩ := split_last (show 0 < X.length by rw [←t];exact Nat.zero_lt_of_lt h.second.lt)
  rw [List.length_append,List.length_singleton] at t
  let y := F.width-1
  have u : y < F.width := Nat.sub_lt a.width (by decide)
  have seek := a.readStar u h t
  have b : M.starA y ≤ W.length := Nat.le_of_lt_succ (h.second.lt.trans_eq t)
  let C := three (M.B y F.limit) (M.starA y) (W.length+1)
  have tr : ThreeRun (W++[C]) (M.B y F.limit) (M.starA y) :=
    ⟨a.path.trans seek.reads,by rw [List.length_append,List.length_singleton,lastLine],
      (h.first.initial (List.prefix_append W [r]) b).lift (List.prefix_append _ _)⟩
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
  obtain ⟨Y,v,path,k,f,g,e,l⟩ := reserve tr n
  have p : IBLP.Path (W++[r]) Y := seek.reads.trans path
  have kept : Kept (W++[r]) Y (M.starA y) := by
    refine ⟨k.bound,?_⟩
    intro i pos ub
    rw [k.eq _ pos ub,lineInitial (List.prefix_append W [C]) (ub.trans b) pos,
      lineInitial (List.prefix_append W [r]) (ub.trans b) pos]
  refine ⟨Y,p,M,kept.layout a (a.path.trans p) ?_,v,by omega,f,g,
    fun i hi => ⟨(e i hi).lt,.one (e i hi)⟩,l⟩
  intro x hx
  rcases (show x ≤ y by unfold y;omega).eq_or_lt with rfl|d
  · exact ⟨h.first.lt,le_rfl⟩
  have s := a.star (show x+1 < F.width by omega)
  exact ⟨s.first.lt,(s.second.lt.trans ((a.gap d u).1.trans
    ((a.below u (.inl rfl)).1.trans h.first.lt))).le⟩

end
end R5TriFrame
