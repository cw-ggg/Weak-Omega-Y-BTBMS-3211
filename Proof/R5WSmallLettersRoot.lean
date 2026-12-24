import R5WKeysProfile

/-! 同一附高内，第一列余根的次父控制后面所有直系兄弟的一空回复。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WSmallLetters
open BTBMS BTBMS.Scan BTBMS.Closure R5KRank R5WBodies R4Validity
noncomputable section
variable {E : Forest} {e : EntryAddr} {j k : Nat} {a c : ColAddr} {r : Nat}

def SecondAt (r : Nat) (tail : Column) (p : Nat) := ∃ q H ys, tail = (q,H)::ys ∧ p ≤ q ∧ q < r

theorem second_cmp {b q : Nat} {xs ys : Column} {f : Forest}
    (lo : r < b) (shape : R5WColors.SmallRoot r ((r,.empty)::xs))
    (le : Tree.cmpCol compare ((r,f)::ys) (Tree.mapCol (shiftVal b k) ((r,.empty)::xs)) ≠ .gt)
    (p : (ys.map Prod.fst)[0]? = some q) : SecondAt r xs q := by
  rw [Tree.mapCol] at le
  simp only [shiftVal,lo.not_ge,↓reduceIte,Tree.cmpCol,spx_compare_self,Tree.empty,Tree.map,Tree.mapCols] at le
  cases f with
  | node cs =>
    cases cs with
    | cons => contradiction
    | nil =>
      cases ys with
      | nil => cases p
      | cons y ys =>
        simp only [List.map_cons,List.getElem?_cons_zero,Option.some.injEq] at p
        rcases shape with u|⟨v,h,rest,l,u⟩
        · cases u; contradiction
        cases u
        refine ⟨v,h,rest,rfl,le_of_not_gt fun bad => ?_,l⟩
        simp [Tree.mapCol,Tree.cmp,Tree.cmpCols,Tree.cmpCol,shiftVal,(l.trans lo).not_ge,p,
          Nat.compare_eq_gt.mpr bad] at le

theorem sibling (std : IsStd E) {xs : Column} (shape : R5WColors.SmallRoot r ((r,.empty)::xs))
    (start : E.colAt a = some ((r,.empty)::xs)) (pc : (parents E c)[0]? = some r)
    (same : c.path = a.path) (l : a.col ≤ c.col) :
    cursor (actualKeys E c) one = 1 ∧ ∀ q, (parents E c)[1]? = some q → SecondAt r xs q := by
  have src := std_inL std
  have pa : (parents E a)[0]? = some r := by simp [parents,start]
  have ma := mem_colAddrs_of_parents pa
  have mc := mem_colAddrs_of_parents pc
  have lo := parent_lt_num src.1 pa
  have le : a.num 0 ≤ c.num 0 := by simp only [ColAddr.num,same]; omega
  have cmp : relKey (c.num 0) (slice E c) ≤ relKey (a.num 0) (slice E a) := by
    rcases l.eq_or_lt with h|h
    · rw [show c = a by cases c;cases a;congr;exact h.symm]
    exact R5WSiblings.row_pair std ma mc same h (fun q eq => Option.some.inj (pc.symm.trans eq) ▸ lo)
  rw [← R5WSiblings.moved le,← not_lt,relKey_lt_iff] at cmp
  obtain ⟨v,vs,hv,va⟩ := headSlice src ma
  obtain rfl := Option.some.inj (hv.symm.trans start)
  obtain ⟨w,ws,hw,wc⟩ := headSlice src mc
  cases w with
  | nil => simp [parents,hw] at pc
  | cons z ys =>
    obtain ⟨p,f⟩ := z
    simp [parents,hw] at pc
    subst p
    have n : Tree.cmpCol compare ((r,f)::ys)
        (Tree.mapCol (shiftVal (a.num 0) (c.num 0-a.num 0)) ((r,.empty)::xs)) ≠ .gt := by
      intro bad
      apply cmp
      rw [show slice E a = .node (slice E a).cols by cases slice E a; rfl,
        show slice E c = .node (slice E c).cols by cases slice E c; rfl,va,wc,ker_shift_node,
        List.map_cons,Forest.lt_iff_cmp,Tree.cmp,Tree.cmpCols,Tree.cmpCol_eq_swap compare _ ((r,f)::ys),bad]
      rfl
    refine ⟨?_,fun q eq => second_cmp lo shape n (by simpa [parents,hw] using eq)⟩
    have empty : f = Tree.empty := by
      cases f with
      | node cs =>
        cases cs with
        | nil => rfl
        | cons =>
          simp only [Tree.mapCol,shiftVal,lo.not_ge,↓reduceIte,Tree.cmpCol,spx_compare_self,
            Tree.empty,Tree.map,Tree.mapCols] at n
          contradiction
    rw [empty] at hw
    simp [actualKeys,hw,cursor,one,Tree.empty,relKey,Tree.map,Tree.mapCols,cursor_nil_right]

abbrev place (e : EntryAddr) (i : Nat) : ColAddr := ⟨e.heightPath,i⟩

theorem direct (src : InL E) {xs : Column}
    (start : E.colAt (place e j) = some ((e.col.num 0,.empty)::xs)) (l : j ≤ k)
    (mem : place e k ∈ E.colAddrs) :
    ∃ i, j ≤ i ∧ (parents E (place e i))[0]? = some (e.col.num 0) ∧ place e k ∈ blockCols E (place e i) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have v := (Tree.mem_colAddrs_iff ..).mp mem
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp v
    obtain ⟨q,H,ys,rfl,lo⟩ := condI_col_D7 (e := e) src.2.1 hc
    have p : (parents E (place e k))[0]? = some q := by simp [parents,hc]
    rcases lo.eq_or_lt with rfl|lt
    · exact ⟨k,l,p,block_mem.mpr ⟨mem,.refl⟩⟩
    let t := q - (e.col.num 0+1)
    have hq := parent_lt_num src.1 p
    rw [place,num_heightPath] at hq
    have u : t < k := by unfold t;omega
    have onS : (place e k).OnStack (place e t) := .inr ⟨rfl,u⟩
    have edge : up E (place e k) = some (place e t) := by
      rw [up,p,Option.bind_some]
      exact (ColAddr.resolve_spec ..).mpr ⟨onS,by rw [place,num_heightPath]; unfold t;omega⟩
    have jt : j ≤ t := by
      by_contra! bad
      have a := (row_iff (a := place e t) src).mp (block_mem.mpr ⟨mem,.single edge⟩)
      have b := (block_mem.mp ((row_iff (a := place e t) (j := j) src).mpr
        ⟨bad.le,l.trans_lt a.2⟩)).2
      rcases Relation.ReflTransGen.cases_head b with h|⟨o,g,r⟩
      · exact bad.ne (congrArg ColAddr.col h.symm)
      have first : (parents E (place e j))[0]? = some (e.col.num 0) := by simp [parents,start]
      change up E (place e j) = some o at g
      rw [up,first,Option.bind_some] at g
      have lower := Under.le r
      rw [ColAddr.resolve_num g,place,num_heightPath] at lower
      omega
    obtain ⟨i,a,b,c⟩ := ih t u jt ((Tree.mem_colAddrs_iff ..).mpr (onStack_colAt v onS))
    exact ⟨i,a,b,block_mem.mpr ⟨mem,.head edge (block_mem.mp c).2⟩⟩

theorem early (std : IsStd E) {xs : Column} {p i : Nat}
    (shape : R5WColors.SmallRoot (e.col.num 0) ((e.col.num 0,.empty)::xs))
    (start : E.colAt (place e j) = some ((e.col.num 0,.empty)::xs)) (l : j ≤ k)
    (pos : place e k ∈ E.colAddrs) (inside : c ∈ blockCols E (place e k))
    (par : (parents E c)[i]? = some p) (lt : p < e.col.num 0) : SecondAt (e.col.num 0) xs p := by
  have src := std_inL std
  obtain ⟨m,jm,first,inM⟩ := direct src start l pos
  have inc := block_mem.mpr ⟨(block_mem.mp inside).1,Under.trans (block_mem.mp inM).2 (block_mem.mp inside).2⟩
  obtain ⟨cur,step⟩ := sibling std shape start first rfl jm
  obtain ⟨q,eq,path⟩ := support src inc par (lt.trans (parent_lt_num src.1 first)) (by
    rintro rfl
    rw [cur]
    cases i with
    | zero => exact (lt.ne (Option.some.inj (par.symm.trans first))).elim
    | succ => omega)
  rw [Scan.resp_eq_parents,cur] at eq
  obtain ⟨u,H,ys,rfl,h,a⟩ := step _ eq
  exact ⟨u,H,ys,rfl,(path_le src.1 path).trans h,a⟩
end
end R5WSmallLetters
