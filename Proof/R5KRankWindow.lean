import R5KRankCap

/-! Stop the cap completion at the block boundary in the sender's actual forest.
A nested route retains a prefix of that block at each enclosing height. -/
set_option autoImplicit false
namespace R5KRank
open BTBMS BTBMS.Scan BTBMS.Closure R4Forest

def rows (E : Forest) (a : ColAddr) : List Column :=
  ((E.forestAt a.path).getD Tree.empty).cols.take (stop E a)

def residual (E : Forest) (a : ColAddr) (n : Nat) : Forest := rtF_G5 (.node (rows E a)) a.col n

variable {E : Forest} {a c : ColAddr}

theorem slice_eq : slice E a = .node ((rows E a).drop a.col) := by
  rw [rows,List.drop_take]; rfl

theorem row_stop (src : InL E) (mem : a ∈ E.colAddrs) : a.col < stop E a :=
  ((row_iff src).mp (block_mem.mpr ⟨mem,.refl⟩)).2

theorem slice_split (src : InL E) (mem : a ∈ E.colAddrs) (n : Nat) :
    slice E a = diamond (((E.colAt a).getD []).take n) (residual E a n) := by
  obtain ⟨G,col,hg,hc,_,_⟩ := localSuffix_spec_G6 mem
  have atA : (rows E a)[a.col]? = some col := by
    rw [rows,List.getElem?_take_of_lt (row_stop src mem),hg]
    rw [Tree.colAt,hg] at hc
    exact hc
  rw [slice_eq,hc,List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp atA).1,
    (List.getElem?_eq_some_iff.mp atA).2]
  simp [residual,rtF_G5,Tree.cols,diamond,List.getD_eq_getElem?_getD,atA]

theorem prefix_le {l r : List Column} (h : l <+: r) : (Tree.node l : Forest) ≤ .node r := by
  obtain ⟨t,rfl⟩ := h
  rw [Forest.le_iff_cmp,Tree.cmp]
  have cmp := ker_cmpCols_append_left l [] t
  rw [List.append_nil] at cmp
  rw [cmp]
  exact cmpCols_nil_ne_gt _ _

theorem slice_le : slice E c ≤ localSuffix E c := prefix_le (List.take_prefix _ _)

private theorem stop_mono (h : Under E a c) (same : c.path = a.path) :
    stop E c ≤ stop E a := by
  by_contra! bad
  unfold stop at bad
  obtain ⟨t,mem,gt⟩ := Finset.lt_sup_iff.mp bad
  obtain ⟨ht,sub⟩ := block_mem.mp mem
  have big := Finset.le_sup (f := fun u : ColAddr => if u.path = a.path then u.col+1 else 0)
    (block_mem.mpr ⟨ht,h.trans sub⟩)
  rw [same] at gt
  exact gt.not_ge big

private theorem window_aux (src : InL E) (hc : c ∈ E.colAddrs) (under : Under E a c)
    {l : List Column} (hg : E.forestAt a.path = some (.node l)) {σ : List (Nat × Nat)}
    (path : c.path = a.path ++ σ) (n k p : Nat)
    (keep : ∀ e, a.container c = some e → n ≤ e.idx) :
    ∃ Y, slice E c ≤ Y ∧ Y ≤ localSuffix E c ∧
      rtF_G5 (replaceAt 0 0 Y σ.length (litCapAux k p σ c.col (.node l))) a.col n ≤
        residual E a n := by
  let N := stop E a
  have rowEq : rows E a = l.take N := by rw [rows,hg]; rfl
  have mem := (Tree.mem_colAddrs_iff E c).mp hc
  have here : (Tree.colAt (Tree.node l) ⟨σ,c.col⟩).isSome := by
    unfold Tree.colAt at mem
    rw [path,Tree.forestAt_append,hg,Option.bind_some] at mem
    exact mem
  have pre {i : Nat} (lt : i < N) : (l.take N).take i = l.take i := by
    rw [List.take_take,min_eq_left lt.le]
  have atI {i : Nat} (lt : i < N) : (l.take N).getD i [] = l.getD i [] := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt lt,List.getD_eq_getElem?_getD]
  rw [residual,rowEq]
  cases σ with
  | nil =>
    rw [List.append_nil] at path
    have lt : c.col < N := lt_of_lt_of_le (row_stop src hc) (stop_mono under path)
    refine ⟨.node ((l.take N).drop c.col),?_,?_,?_⟩
    · rw [slice_eq,rows,path,hg]
      simp only [Option.getD_some,Tree.cols,List.drop_take]
      apply prefix_le
      exact List.take_prefix_take_left (Nat.sub_le_sub_right (stop_mono under path) _)
    · rw [localSuffix,path,hg]
      simp only [Option.getD_some,Tree.cols,List.drop_take]
      exact prefix_le (List.take_prefix _ _)
    · rw [litCapAux_nil,List.length_nil,spx_replaceAt_zero,Tree.cols,← pre lt,List.take_append_drop]
  | cons s σ =>
    obtain ⟨j,u⟩ := s
    obtain ⟨lo,lt⟩ := (inner_iff (a := a) src path hc).mp (block_mem.mpr ⟨hc,under⟩)
    have atJ : (l.take N)[j]? = l[j]? := List.getElem?_take_of_lt lt
    have here' : (Tree.colAt (Tree.node (l.take N)) ⟨(j,u)::σ,c.col⟩).isSome := by
      rw [colAt_node_cons,atJ,← colAt_node_cons]; exact here
    obtain ⟨col,eq⟩ := Option.isSome_iff_exists.mp here
    rw [colAt_node_cons] at eq
    obtain ⟨⟨q,H⟩,he,_⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨col,hcol,hent⟩ := Option.bind_eq_some_iff.mp he
    have entry : (l.getD j [])[u]? = some (q,H) := by rw [List.getD_eq_getElem?_getD,hcol]; exact hent
    have entry' : ((l.take N).getD j [])[u]? = some (q,H) := by rw [atI lt,entry]
    have same : litCapAux k p ((j,u)::σ) c.col (.node l) =
        litCapAux k p ((j,u)::σ) c.col (.node (l.take N)) := by
      rw [litCapAux_cons _ _ _ _ _ _ _ entry,litCapAux_cons _ _ _ _ _ _ _ entry',pre lt,atI lt]
    have arg : localSuffix E c = localSuffix (.node (l.take N)) ⟨(j,u)::σ,c.col⟩ := by
      rw [localSuffix,localSuffix,path,Tree.forestAt_append,hg,Option.bind_some,
        forestAt_node_cons,forestAt_node_cons,atJ]
    have keep' : j = a.col → n ≤ u := by
      intro eq
      exact keep ⟨a,u⟩ ((ColAddr.container_spec ..).mpr ⟨rfl,σ,by
        simp [EntryAddr.heightPath,path,eq]⟩)
    refine ⟨localSuffix E c,slice_le,le_rfl,?_⟩
    rw [same,arg,localSuffix,ctx_pathCut_aux_G5 _ _ _ _ _ here',rtF_pathCut_G5 _ _ lo keep' entry']
    exact pathCut_le_G5 _ _

/-- Keep the capped source fixed, choosing a shorter completion only if the
sender and the later root are at the same level. -/
theorem window (src : InL E) {rd : RootData} {k p : Nat} (up : IsUpward E c k p)
    {sd : StopData} (hs : stopData (litCap E c k p) = some sd)
    (hr : rootData (litCap E c k p) = some rd) (under : Under E rd.col c)
    (keep : ∀ e, rd.col.container c = some e → rd.cursor ≤ e.idx) :
    ∃ Y, slice E c ≤ Y ∧ Y ≤ localSuffix E c ∧
      rootTail (context (litCap E c k p) sd Y) rd rd.cursor ≤ residual E rd.col rd.cursor := by
  obtain rfl := Option.some.inj (hs.symm.trans (stopData_litCap up))
  have hc := (isUpward_iff_parents_D7.mp up).1
  obtain ⟨vis,_,idx,_,_,_⟩ := rootData_spec hs hr
  have va := ((ColAddr.resolve_spec ..).mp vis).1
  have ma := (Tree.mem_colAddrs_iff ..).mpr (onStack_colAt ((Tree.mem_colAddrs_iff ..).mp hc) va)
  obtain ⟨⟨l⟩,_,hg,_⟩ := localSuffix_spec_G6 ma
  obtain ⟨eq,depth⟩ := ker_rootPath hs hr
  have pre : rd.col.path <+: c.path := (rootData_path hs hr).2.2.2.1
  let σ := c.path.drop rd.layer
  have path : c.path = rd.col.path ++ σ := by rw [eq]; exact (List.take_append_drop ..).symm
  obtain ⟨Y,low,high,h⟩ := window_aux src hc under hg path rd.cursor k p keep
  refine ⟨Y,low,high,?_⟩
  have len : rd.col.path.length = rd.layer := (rootData_spec hs hr).2.1.symm
  obtain ⟨col,hcol⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff ..).mp hc)
  have hk : (litCap E c k p).forestAt rd.col.path = some (litCapAux k p σ c.col (.node l)) := by
    rw [litCap_eq_aux hcol,forestAt_litCapAux_prefix _ _ _ _ _ _ pre ⟨col,hcol⟩,hg,len]
    rfl
  rw [eq] at hk
  have ctx := ker_context_forestAt hs Y _ depth _ hk
  rw [← eq] at ctx
  rw [rootTail_eq_rtF_G5 idx ctx]
  rw [show σ.length = colDepth c - rd.layer by unfold σ colDepth; rw [List.length_drop]] at h
  exact h

end R5KRank
