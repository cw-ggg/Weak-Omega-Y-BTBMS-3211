import R5WHistoryPhysical
import R5WBodiesPair
import R5WBlocksKeys

/-! Clearing a closed root leaves its column in place. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WBranches
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank R5WHistory R5WBodies
open R5WCode R5WInternal Encodable
open scoped R5WCode
noncomputable section
variable {E F : Forest} {π : Route} {p : Line} {i j k : Nat} {a : ColAddr}

abbrev code (F : Forest) := encode (enc F)

theorem length (F : Forest) : len StdM (code F) = F.cols.length := by
  rw [code,len_expr,columns,List.length_map]

theorem cellAt (l : i < F.cols.length) : get StdM (code F) i = encode (col F.cols[i]) := by
  rw [code,get_expr _ i (by rw [columns,List.length_map];exact l)]
  simp only [columns,List.getElem_map]

theorem closed_out (v : Context E π p F) (h : R5WBlocks.Closed StdM (code F) i) :
    out E ⟨π,i⟩ = none := by
  obtain ⟨l,t⟩ := h
  rw [length] at l
  have atC := v.current (List.getElem?_eq_getElem l)
  simp only [cellAt l,len_col,entries,List.length_map] at t
  generalize F.cols[i] = c at t atC
  rw [out,Scan.resp_eq_parents,actualKeys,parents,atC,Option.getD_some]
  cases c with
  | nil => simp
  | cons e es =>
    have u := t.resolve_left (Nat.succ_ne_zero _)
    have eq : es = [] := List.length_eq_zero_iff.mp (Nat.succ.inj u.1)
    subst es
    have b := u.2
    change len StdM (StdM.right (get StdM (encode (col [e])) 0)) = 0 at b
    rw [get_col _ _ (by simp [entries])] at b
    change len StdM (StdM.right (StdM.pair (e.1+1) (code e.2))) = 0 at b
    rw [StdM.right_pair,length,List.length_eq_zero_iff] at b
    have empty : e.2 = Tree.empty := by cases e; rename_i g H; cases H; simp [Tree.cols] at b; rw [b]; rfl
    simp [empty,one,cursor,relKey,Tree.empty,Tree.map,Tree.mapCols]

def cleared (E : Forest) (a : ColAddr) : Forest := .node ([] :: (rows E a).drop (a.col+1))

theorem clean_eq (src : InL E) (m : a ∈ E.colAddrs) (h : out E a = none) :
    paid E a = relKey (a.num 0) (cleared E a) := by
  have f := row_stop src m
  have g : (rows E a)[a.col]? = E.colAt a := by
    rw [R5KRank.rows,List.getElem?_take_of_lt f,Tree.colAt]
    cases E.forestAt a.path <;> simp [Tree.empty,Tree.cols]
  rw [out,Scan.resp_eq_parents,parents,List.getElem?_eq_none_iff,List.length_map] at h
  rw [paid,blockKey,residual,rtF_G5,Tree.cols,List.getD_eq_getElem?_getD,g,List.drop_eq_nil_of_le h]
  rfl

theorem body_row (src : InL E) {c : Column} (l : 0 < k) :
    (cleared E a).cols[k]? = some c ↔
      (⟨a.path,a.col+k⟩ : ColAddr) ∈ blockCols E a ∧ E.colAt ⟨a.path,a.col+k⟩ = some c := by
  rw [← slice_row src,slice_eq]
  cases k with
  | zero => omega
  | succ k => simp [cleared,Tree.cols,List.getElem?_drop,Nat.add_assoc,Nat.add_comm 1 k]

theorem pure (src : InL E) (cl : out E a = none) (e : EntryAddr) (x : Cell)
    (h : (cleared E a).entryAt e = some x) : a.num 0 ≤ x.1 := by
  have bound (c : ColAddr) (n : Nat) (mem : c ∈ blockCols E a) (ne : c ≠ a)
      (atC : E.entryAt ⟨c,n⟩ = some x) : a.num 0 ≤ x.1 := by
    have par : (parents E c)[n]? = some x.1 := by rw [parents_getElem?,atC];rfl
    exact closed_support src mem par cl (fun eq => (ne eq).elim)
  obtain ⟨⟨ρ,j⟩,n⟩ := e
  change (Tree.node (cleared E a).cols).entryAt _ = some x at h
  cases ρ with
  | nil =>
    rw [entryAt_nil_D3] at h
    obtain ⟨c,ht,slot⟩ := Option.bind_eq_some_iff.mp h
    have l : 0 < j := by by_contra! u; obtain rfl := Nat.eq_zero_of_le_zero u; cases ht; simp at slot
    obtain ⟨mem,atC⟩ := (body_row src l).mp ht
    exact bound _ n mem (by intro g;have := congrArg ColAddr.col g; simp at this;omega)
      (by rw [Tree.entryAt];simp only [atC,Option.bind_some];exact slot)
  | cons z ρ =>
    obtain ⟨r,s⟩ := z
    rw [entryAt_cons_D3] at h
    obtain ⟨t,ht,sub⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,slot⟩ := Option.bind_eq_some_iff.mp ht
    have l : 0 < r := by by_contra! b; obtain rfl := Nat.eq_zero_of_le_zero b; cases hu; simp at slot
    obtain ⟨mem,atC⟩ := (body_row src l).mp hu
    let c : ColAddr := ⟨a.path ++ (a.col+r,s)::ρ,j⟩
    have atX : E.entryAt ⟨c,n⟩ = some x := by
      unfold Tree.colAt at atC
      obtain ⟨⟨cs⟩,w,d⟩ := Option.bind_eq_some_iff.mp atC
      simp only [Tree.entryAt,Tree.colAt,c,Tree.forestAt_append,w,Option.bind_some]
      change (Tree.node cs).entryAt ⟨⟨(a.col+r,s)::ρ,j⟩,n⟩ = some x
      change cs[a.col+r]? = some u at d
      rw [entryAt_cons_D3,d,Option.bind_some,slot,Option.bind_some];exact sub
    obtain ⟨_,hv,_⟩ := Tree.colAt_of_entryAt atX
    have mc := (Tree.mem_colAddrs_iff E c).mpr (by rw [hv];rfl)
    apply bound c n ((inner_iff (a := a) (j := a.col+r) (m := s) (xs := ρ) src rfl mc).mpr
      ((row_iff src).mp mem)) _ atX
    intro e
    have := congrArg (fun z => z.path.length) e
    simp [c] at this

end
end R5WBranches
