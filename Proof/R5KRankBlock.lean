import R5KRankColor

/-! Physical first-parent subtrees. The finite test walks on addresses, so equal
printed numbers in disjoint heights never identify two occurrences. -/
set_option autoImplicit false
namespace R5KRank
open BTBMS BTBMS.Scan BTBMS.Closure R4Forest

def up (E : Forest) (c : ColAddr) : Option ColAddr :=
  (parents E c)[0]?.bind (c.resolve 0)

def Under (E : Forest) (a c : ColAddr) : Prop :=
  Relation.ReflTransGen (fun t p => up E t = some p) c a

def reaches (E : Forest) (a : ColAddr) (n : Nat) : ColAddr → Bool :=
  (fun (test : ColAddr → Bool) c => decide (c = a) || (up E c).any test)^[n]
    (fun c => decide (c = a))

private theorem reaches_succ (E : Forest) (a c : ColAddr) (n : Nat) :
    reaches E a (n+1) c = (decide (c = a) || (up E c).any (reaches E a n)) := by
  unfold reaches
  rw [Function.iterate_succ_apply']

def blockCols (E : Forest) (a : ColAddr) : Finset ColAddr :=
  E.colAddrs.toFinset.filter fun c => reaches E a (c.num 0) c

def weight (E : Forest) (a : ColAddr) : Nat := (blockCols E a).card

variable {E : Forest} {a c p : ColAddr}

theorem up_lt (h : up E c = some p) : p.num 0 < c.num 0 := by
  obtain ⟨q,_,res⟩ := Option.bind_eq_some_iff.mp h
  rw [ColAddr.resolve_num res]
  exact ColAddr.resolve_lt res

theorem Under.le (h : Under E a c) : a.num 0 ≤ c.num 0 := by
  induction h with
  | refl => exact le_rfl
  | tail _ step ih => exact (up_lt step).le.trans ih

theorem Under.trans (h : Under E a p) (g : Under E p c) : Under E a c :=
  Relation.ReflTransGen.trans g h

theorem reaches_iff {n : Nat} (hn : c.num 0 ≤ n) : reaches E a n c = true ↔ Under E a c := by
  induction n generalizing c with
  | zero =>
    rw [reaches,Function.iterate_zero_apply,decide_eq_true_eq]
    constructor
    · rintro rfl; exact .refl
    · intro h
      rcases Relation.ReflTransGen.cases_head h with eq | ⟨p,next,_⟩
      · exact eq
      · have := up_lt next; omega
  | succ n ih =>
    rw [reaches_succ, Bool.or_eq_true, decide_eq_true_eq, Option.any_eq_true]
    constructor
    · rintro (rfl | ⟨p,next,path⟩)
      · exact .refl
      · exact .head next ((ih (c := p) (by have := up_lt next; omega)).mp path)
    · intro h
      rcases Relation.ReflTransGen.cases_head h with eq | ⟨p,next,path⟩
      · exact Or.inl eq
      · exact Or.inr ⟨p,next,(ih (c := p) (by have := up_lt next; omega)).mpr path⟩

theorem block_mem : c ∈ blockCols E a ↔ c ∈ E.colAddrs ∧ Under E a c := by
  simp only [blockCols, Finset.mem_filter, List.mem_toFinset, reaches_iff le_rfl]

theorem Under.smaller (h : Under E a c) (ha : a ∈ E.colAddrs) (lt : a.num 0 < c.num 0) :
    weight E c < weight E a := by
  apply Finset.card_lt_card
  have sub : blockCols E c ⊆ blockCols E a := by
    intro z hz
    obtain ⟨mem,under⟩ := block_mem.mp hz
    exact block_mem.mpr ⟨mem,h.trans under⟩
  exact (Finset.ssubset_iff_of_subset sub).mpr
    ⟨a,block_mem.mpr ⟨ha,.refl⟩,fun hx => lt.not_ge (block_mem.mp hx).2.le⟩

/-- Read the empty-query path on the stack of `c` as actual first-parent edges. -/
theorem under_path {d : ColAddr} {m x : Nat} (src : InL E) (path : Path E (actualKeys E) c [] m x)
    (start : ∃ t, c.resolve 0 m = some t ∧ Under E t d) :
    ∃ o, c.resolve 0 x = some o ∧ Under E o d := by
  induction path with
  | refl => exact start
  | @tail z y _ edge ih =>
    obtain ⟨t,ht,under⟩ := ih
    have lt := edge_lt src.1 edge
    obtain ⟨u,hu,hr⟩ := edge
    obtain rfl := Option.some.inj (hu.symm.trans ht)
    rw [Scan.resp_eq_parents,cursor_nil_right] at hr
    obtain ⟨o,ho⟩ := Option.isSome_iff_exists.mp
      ((ColAddr.resolve_isSome_iff 0 c y).mpr ⟨Nat.zero_le _,lt.trans (ColAddr.resolve_lt ht)⟩)
    refine ⟨o,ho,.tail under ?_⟩
    rw [up,hr,Option.bind_some,ColAddr.resolve_of_resolve_lt ht lt,ho]

/-- All parents, including those beyond the first slot, are first-parent ancestors. -/
theorem under_slot (src : InL E) (hc : c ∈ E.colAddrs) {i m : Nat}
    (hm : (parents E c)[i]? = some m) : ∃ t, c.resolve 0 m = some t ∧ Under E t c := by
  induction i generalizing m with
  | zero =>
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp
      ((ColAddr.resolve_isSome_iff 0 c m).mpr ⟨Nat.zero_le _,parent_lt_num src.1 hm⟩)
    exact ⟨t,ht,.single (by rw [up,hm,Option.bind_some,ht])⟩
  | succ i ih =>
    have prior : i < (parents E c).length := (Nat.lt_succ_self i).trans
      (List.getElem?_eq_some_iff.mp hm).1
    have hp := List.getElem?_eq_getElem prior
    have h := src.2.2.2.1 c hc (i+1) m hm
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hp, Option.getD_some] at h
    exact under_path src (path_nesting_path src.1 src.2.2.2.1 c (by constructor)
      (cutQuery_noninc _ _) (nil_le_list _) h) (ih hp)

theorem actual_sender (F : Exit) {x : Nat} (path : F.emptyPath F.m x) :
    ∃ a, F.c.resolve 0 x = some a ∧ a ∈ F.E.colAddrs ∧ Under F.E a F.c ∧
      weight F.E F.c < weight F.E a := by
  obtain ⟨o,ho,under⟩ := under_path F.src path (under_slot F.src F.col F.before)
  have vis := (ColAddr.resolve_spec 0 F.c o x).mp ho
  have mem := (Tree.mem_colAddrs_iff F.E o).mpr
    (onStack_colAt ((Tree.mem_colAddrs_iff F.E F.c).mp F.col) vis.1)
  exact ⟨o,ho,mem,under,under.smaller mem (ColAddr.num_lt_of_onStack 0 vis.1)⟩

/-- A whole attached height stays in its host block. First prove this at the
immediate level by condition I, then recurse through the address. -/
theorem height_row (src : InL E) (e : EntryAddr) {j : Nat}
    (hc : (⟨e.heightPath,j⟩ : ColAddr) ∈ E.colAddrs) : Under E e.col ⟨e.heightPath,j⟩ := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let c : ColAddr := ⟨e.heightPath,j⟩
    have mem := (Tree.mem_colAddrs_iff E c).mp hc
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp mem
    obtain ⟨q,H,rest,rfl,le⟩ := condI_col_D7 (e := e) src.2.1 hl
    have hp : (parents E c)[0]? = some q := by simp [parents,hl]
    rcases le.eq_or_lt with eq | lt
    · have host : e.Contains c := List.prefix_refl _
      exact .single (by rw [up,hp,Option.bind_some,← eq,EntryAddr.resolve_host host])
    · let i := q - (e.col.num 0 + 1)
      have lq := parent_lt_num src.1 hp
      change q < ColAddr.num 0 ⟨e.heightPath,j⟩ at lq
      rw [num_heightPath] at lq
      have ij : i < j := by unfold i; omega
      have visible : c.OnStack ⟨e.heightPath,i⟩ := Or.inr ⟨rfl,ij⟩
      have res : c.resolve 0 q = some ⟨e.heightPath,i⟩ :=
        (ColAddr.resolve_spec ..).mpr ⟨visible,by rw [num_heightPath]; unfold i; omega⟩
      exact .head (show up E c = some ⟨e.heightPath,i⟩ by rw [up,hp,Option.bind_some,res])
        (ih i ij ((Tree.mem_colAddrs_iff ..).mpr (onStack_colAt mem visible)))

theorem height_inside (src : InL E) (e : EntryAddr) (hc : c ∈ E.colAddrs) (inside : e.Contains c) :
    Under E e.col c := by
  obtain ⟨xs,hxs⟩ := inside
  obtain ⟨π,j⟩ := c
  change e.heightPath ++ xs = π at hxs
  subst π
  induction xs using List.reverseRecOn generalizing j with
  | nil => rw [List.append_nil] at hc ⊢; exact height_row src e hc
  | append_singleton xs x ih =>
    let o : EntryAddr := ⟨⟨e.heightPath ++ xs,x.1⟩,x.2⟩
    rw [← List.append_assoc] at hc ⊢
    have sub : o.Contains ⟨o.heightPath,j⟩ := List.prefix_refl _
    have mem := (Tree.mem_colAddrs_iff E ⟨o.heightPath,j⟩).mp hc
    have vis := ((ColAddr.resolve_spec ..).mp (EntryAddr.resolve_host sub)).1
    exact (ih x.1 ((Tree.mem_colAddrs_iff ..).mpr (onStack_colAt mem vis))).trans (height_row src o hc)

theorem before_under {π : List (Nat × Nat)} {j : Nat} (src : InL E)
    (hc : (⟨π,j+1⟩ : ColAddr) ∈ E.colAddrs) (step : up E ⟨π,j+1⟩ = some p) :
    Under E p ⟨π,j⟩ := by
  obtain ⟨m,hm,res⟩ := Option.bind_eq_some_iff.mp step
  have path := src.2.2.2.1 _ hc 0 m hm
  simp only [cutQuery_zero, if_true] at path
  have pv : ColAddr.resolve 0 ⟨π,j+1⟩ (ColAddr.num 0 ⟨π,j+1⟩ - 1) = some ⟨π,j⟩ :=
    (ColAddr.resolve_spec ..).mpr ⟨Or.inr ⟨rfl,Nat.lt_succ_self _⟩,by simp [ColAddr.num]⟩
  obtain ⟨o,ho,h⟩ := under_path (d := ⟨π,j⟩) src path ⟨_,pv,.refl⟩
  obtain rfl := Option.some.inj (ho.symm.trans res)
  exact h

theorem interval {π : List (Nat × Nat)} {i j k : Nat} (src : InL E)
    (hc : (⟨π,k⟩ : ColAddr) ∈ blockCols E ⟨π,i⟩) (lo : i ≤ j) (hi : j ≤ k) :
    (⟨π,j⟩ : ColAddr) ∈ blockCols E ⟨π,i⟩ := by
  induction k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hi; exact hc
  | succ k ih =>
    rcases hi.eq_or_lt with rfl | lt
    · exact hc
    obtain ⟨mem,under⟩ := block_mem.mp hc
    rcases Relation.ReflTransGen.cases_head under with eq | ⟨p,step,hp⟩
    · cases eq; omega
    refine ih (block_mem.mpr ⟨?_, Under.trans hp (before_under src mem step)⟩) (by omega)
    exact (Tree.mem_colAddrs_iff ..).mpr (onStack_colAt ((Tree.mem_colAddrs_iff ..).mp mem)
      (Or.inr ⟨rfl,Nat.lt_succ_self _⟩))

/-- The first column outside the block at its root level. -/
def stop (E : Forest) (a : ColAddr) : Nat :=
  (blockCols E a).sup fun t => if t.path = a.path then t.col+1 else 0

theorem row_iff (src : InL E) {j : Nat} :
    (⟨a.path,j⟩ : ColAddr) ∈ blockCols E a ↔ a.col ≤ j ∧ j < stop E a := by
  constructor
  · intro h
    have le := (block_mem.mp h).2.le
    constructor
    · simp only [ColAddr.num] at le; omega
    · have hb := Finset.le_sup (f := fun t : ColAddr => if t.path = a.path then t.col+1 else 0) h
      simpa [stop] using hb
  · rintro ⟨lo,hi⟩
    obtain ⟨⟨π,k⟩,mem,big⟩ := Finset.lt_sup_iff.mp hi
    split at big
    · rename_i same
      change π = a.path at same
      subst π
      exact interval src mem lo (Nat.le_of_lt_succ big)
    · omega

theorem Under.visible (h : Under E a c) : c = a ∨ c.OnStack a := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ step ih =>
    obtain ⟨q,_,res⟩ := Option.bind_eq_some_iff.mp step
    have vis := ((ColAddr.resolve_spec ..).mp res).1
    rcases ih with rfl | prev
    · exact Or.inr vis
    · exact Or.inr ((ColAddr.onStack_iff_of_onStack 0 prev
        (ColAddr.num_lt_of_onStack 0 vis)).mp vis)

theorem Under.comparable (h : Under E a c) (g : Under E p c) : Under E a p ∨ Under E p a := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inr g
  | head step tail ih =>
    rcases Relation.ReflTransGen.cases_head g with rfl | ⟨_,step',tail'⟩
    · exact Or.inl (.head step tail)
    · obtain rfl := Option.some.inj (step.symm.trans step')
      exact ih tail'

theorem inner_iff (src : InL E) {j m : Nat} {xs : List (Nat × Nat)}
    (path : c.path = a.path ++ (j,m) :: xs) (hc : c ∈ E.colAddrs) :
    c ∈ blockCols E a ↔ a.col ≤ j ∧ j < stop E a := by
  let e : EntryAddr := ⟨⟨a.path,j⟩,m⟩
  have inside : e.Contains c := ⟨xs,by simp [e,EntryAddr.heightPath,path]⟩
  have below := height_inside src e hc inside
  have mem := (Tree.mem_colAddrs_iff E e.col).mpr
    (onStack_colAt ((Tree.mem_colAddrs_iff ..).mp hc)
      ((ColAddr.resolve_spec ..).mp (EntryAddr.resolve_host inside)).1)
  rw [← row_iff src]
  constructor
  · intro h
    have under := (block_mem.mp h).2
    refine block_mem.mpr ⟨mem,?_⟩
    rcases under.comparable below with yes | rev
    · exact yes
    have le : a.col ≤ j := by
      rcases under.visible with eq | ⟨i,u,v,hi,hp,hu⟩ | ⟨hp,_⟩
      · rw [eq] at path; have := congrArg List.length path; simp at this
      · have il := (List.getElem?_eq_some_iff.mp hi).1
        have len := congrArg List.length hp
        rw [List.length_take,min_eq_left il.le] at len
        subst i
        rw [path] at hi
        simp at hi
        exact hu.trans hi.1.symm.le
      · rw [path] at hp; have := congrArg List.length hp; simp at this
    have revle := rev.le
    simp only [e,ColAddr.num] at revle
    obtain rfl : j = a.col := by omega
    exact .refl
  · intro h
    exact block_mem.mpr ⟨hc,Under.trans (block_mem.mp h).2 below⟩

def slice (E : Forest) (a : ColAddr) : Forest :=
  let F := (E.forestAt a.path).getD Tree.empty
  .node ((F.cols.drop a.col).take (stop E a - a.col))

theorem slice_row (src : InL E) (i : Nat) (row : Column) :
    (slice E a).cols[i]? = some row ↔
      (⟨a.path,a.col+i⟩ : ColAddr) ∈ blockCols E a ∧ E.colAt ⟨a.path,a.col+i⟩ = some row := by
  rw [row_iff src]
  simp only [slice,Tree.cols,List.getElem?_take,List.getElem?_drop,Tree.colAt]
  split
  · rename_i h
    rw [and_iff_right (show a.col ≤ a.col+i ∧ a.col+i < stop E a by omega)]
    cases E.forestAt a.path <;> simp [Tree.empty]
  · rename_i h
    simp [show ¬a.col+i < stop E a by omega]

end R5KRank
