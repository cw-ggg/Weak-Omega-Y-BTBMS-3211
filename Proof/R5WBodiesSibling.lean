import R5WBodiesSource

/-! Adjacent whole sibling blocks, with arbitrary nested heights. -/
set_option autoImplicit false
namespace R5WBodies
open BTBMS BTBMS.Scan BTBMS.Closure R4Forest R5KRank
variable {E : Forest} {a c : ColAddr}

theorem walkUp {t : ColAddr} {i : Nat} (h : Under E a t) (r : c.resolve 0 i = some t) :
    Path E (actualKeys E) c [] i (a.num 0) := by
  induction h using Relation.ReflTransGen.head_induction_on generalizing i with
  | refl => rw [ColAddr.resolve_num r]; exact .refl
  | @head t p e _ ih =>
    obtain ⟨q,first,vis⟩ := Option.bind_eq_some_iff.mp e
    have l := ColAddr.resolve_lt vis
    rw [ColAddr.resolve_num r] at l
    refine .head ⟨t,r,?_⟩ (ih (i := q) ?_)
    · rw [Scan.resp_eq_parents,cursor_nil_right]; exact first
    rwa [ColAddr.resolve_of_resolve_lt r l] at vis

theorem atBoundary (src : InL E) (ma : a ∈ E.colAddrs) (same : c.path = a.path)
    (next : c.col = stop E a) :
    Path E (actualKeys E) c [] (c.num 0 - 1) (a.num 0) := by
  have l := row_stop src ma
  let t : ColAddr := ⟨a.path,c.col-1⟩
  have u : t ∈ blockCols E a := (row_iff src).mpr (by omega)
  apply walkUp (block_mem.mp u).2
  exact (ColAddr.resolve_spec ..).mpr ⟨.inr ⟨same.symm,show c.col-1 < c.col by omega⟩,
    by simp only [t,ColAddr.num,same]; omega⟩

theorem adjacentKernel (std : IsStd E) (ma : a ∈ E.colAddrs) (mc : c ∈ E.colAddrs)
    (same : c.path = a.path) (next : c.col = stop E a)
    (low : ∀ q, (parents E c)[0]? = some q → q < a.num 0) :
    slice E c < shift (a.num 0) (c.num 0 - a.num 0)
      (.node ((slice E a).cols ++ (slice E c).cols)) := by
  have src := std_inL std
  have l : a.col < c.col := next.symm ▸ row_stop src ma
  have lt : a.num 0 < c.num 0 := by simp only [ColAddr.num,same]; omega
  have up := isUpward_iff_parents_D7.mpr ⟨mc,Nat.zero_le _,low⟩
  have v := condV_litCap_D7 src.1 mc (Nat.zero_le _) lt
  have legal := condI_litCap_D7 (p := a.num 0) src.2.1 mc (Nat.zero_le _) (by
    intro _ π ci ei hp
    rw [same] at hp
    simp [ColAddr.num,hp]; omega)
  have fin := active_path_of_actual_G3 mc (k := 0)
    (fun _ he hc => (barrier_joint src.1 src.2.2.2.1 src.2.2.2.2 he mc hc (Nat.zero_le _)).1)
    (y := a.num 0) (by rw [cutQuery_zero,cutStart,if_pos rfl]; exact atBoundary src ma same next)
  have success := cap_completion src (std_condP std) (cof_of_KS src (KS_std std))
    _ _ _ up v legal (condAK_litCap_D7 src up fin)
  obtain ⟨sd,rd,hs,hr,_,lt'⟩ := success_down_G7 v success (slice_le (c := c))
  obtain rfl := Option.some.inj (hs.symm.trans (stopData_litCap up))
  have cur := rootCursor_litCap_G4 up hr
  rw [cutQuery_zero,cursor_nil_right] at cur
  obtain ⟨res,_,idx,_⟩ := rootData_spec hs hr
  have eq : rd.col = a := Option.some.inj (res.symm.trans
    ((ColAddr.resolve_spec ..).mpr ⟨.inr ⟨same.symm,l⟩,rfl⟩))
  obtain ⟨⟨cs⟩,col,hg,hc,_,len⟩ := localSuffix_spec_G6 mc
  have hk : (litCap E c 0 (a.num 0)).forestAt c.path = some
      (litCapAux 0 (a.num 0) [] c.col (.node cs)) := by
    rw [litCap_eq_aux hc,forestAt_litCapAux_prefix _ _ _ _ _ _ (List.prefix_refl _) ⟨col,hc⟩,
      hg,List.drop_length]; rfl
  rw [filling_identity v hs hr,cur] at lt'
  have ctx := ker_context_forestAt hs (slice E c) _ (le_refl _) _ (by
    simp only [colDepth,List.take_length]; exact hk)
  simp only [colDepth,List.take_length,Nat.sub_self,litCapAux_nil,spx_replaceAt_zero] at ctx
  have ctx2 : (context (litCap E c 0 (a.num 0)) ⟨colDepth c,c,c.num 0,a.num 0,((E.colAt c).getD []).take 0⟩ (slice E c)).forestAt rd.col.path = some (.node (cs.take c.col ++ (slice E c).cols)) := by rw [eq,← same]; exact ctx
  rw [rootTail_eq_rtF_G5 idx ctx2,eq] at lt'
  simp only [rtF_G5,Tree.cols,List.drop_zero,List.take_zero,period,diamond,ker_shift_node,
    List.map_cons,List.nil_append] at lt'
  have len' : c.col ≤ cs.length := by simp only [Tree.cols] at len; omega
  let W := cs.take c.col ++ (slice E c).cols
  have lenW : a.col < W.length := by
    simp only [W,List.length_append,List.length_take,min_eq_left len']; omega
  have drop : W.drop a.col = (slice E a).cols ++ (slice E c).cols := by
    rw [slice_eq,rows,← same,hg,← next]
    exact List.drop_append_of_le_length (by rw [List.length_take,min_eq_left len']; exact l.le)
  rw [← drop,List.drop_eq_getElem_cons lenW,ker_shift_node,List.map_cons]
  rw [← show W.getD a.col [] = W[a.col] by rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lenW]; rfl]
  exact lt'

/-- After exhausting the copy of the first block the next column cannot
be greater than a continuation of the second block. -/
theorem truncate {A B : List Column} {y : Column} {ys : List Column}
    (high : ∀ i, i ≥ A.length → ∀ t, B[i]? = some t → Tree.cmpCol compare t y = .gt)
    (h : Tree.cmpCols compare B (A ++ y :: ys) = .lt) : Tree.cmpCols compare B A ≠ .gt := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => simp [Tree.cmpCols]
    | cons t ts =>
      have bad := high 0 le_rfl t rfl
      simp only [List.nil_append,Tree.cmpCols] at h
      cases e : Tree.cmpCol compare t y <;> simp [e] at h bad
  | cons x xs ih =>
    cases B with
    | nil => simp [Tree.cmpCols]
    | cons t ts =>
      simp only [List.cons_append,Tree.cmpCols] at h ⊢
      cases e : Tree.cmpCol compare t x <;> simp [e] at h ⊢
      exact ih (fun i l u hu => high (i+1) (Nat.succ_le_succ l) u hu) h

theorem deep (src : InL E) {i : Nat} (pos : 0 < i) {t : Column}
    (h : (slice E c).cols[i]? = some t) :
    ∃ p H ts, t = (p,H) :: ts ∧ c.num 0 ≤ p := by
  obtain ⟨mem,col⟩ := (slice_row src i t).mp h
  have under := (block_mem.mp mem).2
  rcases Relation.ReflTransGen.cases_head under with eq|⟨o,hp,tail⟩
  · have e := congrArg ColAddr.col eq; simp at e; omega
  obtain ⟨q,first,res⟩ := Option.bind_eq_some_iff.mp hp
  cases t with
  | nil => simp [parents,col] at first
  | cons u ts =>
    simp [parents,col] at first
    have l := R5KRank.Under.le tail
    rw [ColAddr.resolve_num res,← first] at l
    exact ⟨_,_,_,rfl,l⟩

theorem headSlice (src : InL E) (mc : c ∈ E.colAddrs) :
    ∃ t ts, E.colAt c = some t ∧ (slice E c).cols = t :: ts := by
  obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff ..).mp mc)
  have h : (slice E c).cols[0]? = some t :=
    (slice_row src _ _).mpr ⟨block_mem.mpr ⟨mc,.refl⟩,e⟩
  cases q : (slice E c).cols with
  | nil => rw [q] at h; contradiction
  | cons v vs => rw [q] at h; cases h; exact ⟨_,_,e,rfl⟩

theorem adjacent (std : IsStd E) (ma : a ∈ E.colAddrs) (mc : c ∈ E.colAddrs)
    (same : c.path = a.path) (next : c.col = stop E a)
    (low : ∀ q, (parents E c)[0]? = some q → q < a.num 0) :
    relKey (c.num 0) (slice E c) ≤ relKey (a.num 0) (slice E a) := by
  have src := std_inL std
  have l := row_stop src ma
  have lt : a.num 0 < c.num 0 := by simp only [ColAddr.num,same]; omega
  have h := adjacentKernel std ma mc same next low
  obtain ⟨t,ts,ct,bt⟩ := headSlice src mc
  obtain ⟨u,us,_,atA⟩ := headSlice src ma
  let f := Tree.mapCol (shiftVal (a.num 0) (c.num 0 - a.num 0))
  rw [ker_shift_node,List.map_append,bt,List.map_cons] at h
  have below : slice E c ≤ shift (a.num 0) (c.num 0 - a.num 0) (slice E a) := by
    have b : Tree.node (slice E c).cols = slice E c := by cases slice E c; rfl
    have e : Tree.node (slice E a).cols = slice E a := by cases slice E a; rfl
    conv_lhs => rw [← b]
    conv_rhs => rw [← e,ker_shift_node]
    rw [Forest.le_iff_cmp,Tree.cmp]
    apply truncate (y := f t) (ys := ts.map f) _ (by rw [← b] at h; exact h)
    intro i hi v hv
    rw [List.length_map,atA,List.length_cons] at hi
    obtain ⟨p,H,vs,rfl,large⟩ := deep src (by omega) hv
    cases t with
    | nil => rfl
    | cons q qs =>
      have lo := low q.1 (by simp [parents,ct])
      have qp := (lo.trans lt).trans_le large
      simp [f,Tree.mapCol,Tree.cmpCol,shiftVal,lo.not_ge,compare_gt_iff_gt.mpr qp]
  rcases below.eq_or_lt with eq|sl
  · rw [eq]
    have e := kappa_eq_E3 (a.num 0) (c.num 0 - a.num 0) 1 (a.num 0) (Or.inr le_rfl) (slice E a)
    rw [kappa_fix _ _ _ _ le_rfl,Nat.one_mul,Nat.add_sub_of_le lt.le] at e
    exact e.symm.le
  exact (shift_bound lt.le sl).le

def complete (E : Forest) (a : ColAddr) := relKey (a.num 0) (slice E a)

/-- A row of arbitrary length, including the exterior empty-root case.
The index order need not be externally well founded. -/
structure Siblings {I : Type} [LinearOrder I] (succ : I → I) (n : I) where
  E : Forest
  std : IsStd E
  addr : I → ColAddr
  mem : ∀ j, j < n → addr j ∈ E.colAddrs
  order : ∀ i j, i < j → j < n → (addr i).col < (addr j).col
  edge : ∀ i, succ i < n → (addr (succ i)).path = (addr i).path ∧
    (addr (succ i)).col = stop E (addr i) ∧
    ∀ q, (parents E (addr (succ i)))[0]? = some q → q < (addr i).num 0

theorem Siblings.decreasing {I : Type} [LinearOrder I] {succ : I → I} {n : I}
    (w : Siblings succ n) (next : ∀ i j, j < succ i ↔ j ≤ i) {i j : I} (l : i ≤ j) (h : j < n) :
    complete w.E (w.addr j) ≤ complete w.E (w.addr i) := by
  suffices ∀ b i, (w.addr j).col < (w.addr i).col + b → i ≤ j →
      complete w.E (w.addr j) ≤ complete w.E (w.addr i) by
    exact this ((w.addr j).col + 1) _ (by omega) l
  intro b
  induction b with
  | zero =>
    intro i hi e
    rcases e.eq_or_lt with rfl|a
    · exact le_rfl
    have t := w.order _ _ a h; omega
  | succ b ih =>
    intro i hi e
    rcases e.eq_or_lt with rfl|a
    · exact le_rfl
    have k : succ i ≤ j := le_of_not_gt (fun r => a.not_ge ((next _ _).mp r))
    have z := k.trans_lt h
    have up := w.order _ _ ((next i i).mpr le_rfl) z
    obtain ⟨same,stop,lo⟩ := w.edge i z
    exact (ih _ (by omega) k).trans
      (adjacent w.std (w.mem _ (a.trans h)) (w.mem _ z) same stop lo)

/-- At the exterior level the first column past a complete block cannot
have a parent if the root of the block is empty. -/
def outer (i : Nat) : ColAddr := ⟨[],i⟩

theorem endEmpty (src : InL E) {i : Nat} (empty : E.colAt (outer i) = some [])
    (mem : outer (stop E (outer i)) ∈ E.colAddrs) :
    E.colAt (outer (stop E (outer i))) = some [] := by
  let n := stop E (outer i)
  have ma := (Tree.mem_colAddrs_iff ..).mpr (show (E.colAt (outer i)).isSome by rw [empty]; rfl)
  have l : i < n := row_stop src ma
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff ..).mp mem)
  cases t with
  | nil => exact ht
  | cons u us =>
    have first : (parents E (outer n))[0]? = some u.1 := by simp [parents,show E.colAt (outer n) = _ from ht]
    have ln := parent_lt_num src.1 first
    have vis := (ColAddr.resolve_isSome_iff 0 (outer n) u.1).mpr ⟨Nat.zero_le _,ln⟩
    obtain ⟨p,res⟩ := Option.isSome_iff_exists.mp vis
    have step : R5KRank.up E (outer n) = some p := by rw [R5KRank.up,first,Option.bind_some,res]
    have sub : Under E p (outer (n-1)) := by
      have e : n-1+1 = n := by omega
      apply before_under (π := []) (j := n-1) src
      · rw [e]; exact mem
      rw [e]; exact step
    have b : outer (n-1) ∈ blockCols E (outer i) := (row_iff src).mpr
      ⟨show i ≤ n-1 by omega,show n-1 < n by omega⟩
    have g : Under E (outer i) p := by
      rcases R5KRank.Under.comparable (block_mem.mp b).2 sub with k|k
      · exact k
      rcases Relation.ReflTransGen.cases_head k with e|⟨a,edge,_⟩
      · rw [e]; exact .refl
      simp [R5KRank.up,parents,empty] at edge
    have inc : outer n ∈ blockCols E (outer i) := block_mem.mpr ⟨mem,.head step g⟩
    exact (lt_irrefl n ((row_iff src).mp inc).2).elim

theorem outerPair (std : IsStd E) {i j : Nat} (ei : E.colAt (outer i) = some [])
    (ej : E.colAt (outer j) = some []) (l : i ≤ j) :
    complete E (outer j) ≤ complete E (outer i) := by
  have src := std_inL std
  have ma := (Tree.mem_colAddrs_iff ..).mpr (show (E.colAt (outer i)).isSome by rw [ei]; rfl)
  have mc := (Tree.mem_colAddrs_iff ..).mpr (show (E.colAt (outer j)).isSome by rw [ej]; rfl)
  rcases l.eq_or_lt with rfl|lt
  · exact le_rfl
  let n := stop E (outer i)
  have lo : i < n := row_stop src ma
  have hi : n ≤ j := by
    by_contra! fail
    have inc : outer j ∈ blockCols E (outer i) := (row_iff src).mpr ⟨lt.le,fail⟩
    rcases Relation.ReflTransGen.cases_head (block_mem.mp inc).2 with e|⟨_,edge,_⟩
    · exact lt.ne (congrArg ColAddr.col e.symm)
    simp [R5KRank.up,parents,ej] at edge
  have mn : outer n ∈ E.colAddrs := by
    rcases hi.eq_or_lt with e|t
    · rwa [e]
    exact (Tree.mem_colAddrs_iff ..).mpr (onStack_colAt ((Tree.mem_colAddrs_iff ..).mp mc)
      (Or.inr ⟨rfl,t⟩))
  have en : E.colAt (outer n) = some [] := endEmpty src ei mn
  exact (outerPair std en ej hi).trans (adjacent std ma mn rfl rfl (by simp [parents,en]))
termination_by j-i
decreasing_by omega
end R5WBodies
