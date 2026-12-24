import R5WHistoryInterval

/-! Complete standard validation, including transfer of the unmodified
physical prefix at every possible entry. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WHistory
open R5WInternal R5WCode Encodable TBMS.Native OneY.PairPTO.ACA
open R4Validity
noncomputable section

theorem listed_std {x : Expr} {u : View} (h : u ∈ views x) :
    Listed StdM (encode x) u.1 (stackCode u.2) := by
  have m : ticket u ∈ cells (index StdM (encode x)) := by
    rw [index_cells];exact List.mem_map_of_mem h
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp m
  refine ⟨j,by rw [len_std];exact (List.getElem?_eq_some_iff.mp hj).1,?_⟩
  rw [get_std,List.getD_eq_getElem?_getD,hj];rfl

theorem attached_std (s : Line) (b : Nat) (le : b ≤ s.length) (y : Expr) :
    Attached StdM (stackCode s) b (encode y) (stackCode (s.take b ++ y.columns)) := by
  have l : (s.take b).length = b := by rw [List.length_take,min_eq_left le]
  rw [Attached,stack_len,List.length_append,l,add_std,len_expr]
  refine ⟨rfl,?_,?_⟩
  · intro j hj
    rw [get_std,get_std,stack_cells,stack_cells,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_map,List.getElem?_map,List.getElem?_append_left (by omega),List.getElem?_take_of_lt hj]
  intro j hj
  rw [add_std,get_expr _ _ hj]
  apply stack_get
  rw [List.getElem?_append_right (by omega),l,Nat.add_sub_cancel_left,List.getElem?_eq_getElem hj]

theorem heights_std {x : Expr} {u : View} (h : u ∈ views x) {t : Nat} (l : t < u.2.length)
    (ge : u.1 ≤ t) : Heights StdM (encode x) (stackCode u.2) t := by
  obtain ⟨p,y,rfl,f⟩ := decompose x h
  change p.length ≤ t at ge
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ge
  change p.length+j < (p ++ y.columns).length at l
  rw [List.length_append] at l
  have lj : j < y.columns.length := by omega
  have d := List.getElem?_eq_getElem lj
  have a : (p ++ y.columns)[p.length+j]? = some y.columns[j] := by
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,d]
  simp only [Heights,stack_get a,len_col]
  intro k hk
  let e := y.columns[j].entries[k]
  have m := f _ (children d (List.getElem_mem hk) (root_mem e.2))
  have bound : p.length+j+1 ≤ (p ++ y.columns).length := by rw [List.length_append];omega
  have eq : (p ++ y.columns).take (p.length+j+1) = p ++ y.columns.take (j+1) := by
    rw [List.take_append,List.take_of_length_le (l := p) (by omega),show p.length+j+1-p.length = j+1 by omega]
  rw [push_assoc,← eq] at m
  have n : Listed StdM (encode x) (p.length+j+1)
      (stackCode ((p ++ y.columns).take (p.length+j+1) ++ e.2.columns)) := by
    simpa only [push,List.length_take,min_eq_left bound,Nat.add_zero] using listed_std m
  obtain ⟨z,hz,v⟩ := n
  refine ⟨z,hz,?_⟩
  rw [get_col _ k hk]
  have b : StdM.right (encode e) = encode e.2 := StdM.right_pair _ _
  simp only [v,StdM.left_pair,StdM.right_pair]
  exact ⟨rfl,by rw [show y.columns[j].entries[k] = e from rfl,b];exact attached_std _ _ bound _⟩

theorem layer_std {E : BTBMS.Forest} (src : BTBMS.Scan.InL E) {u : View} (h : u ∈ views (enc E)) :
    Layer StdM (encode (enc E)) u.1 (stackCode u.2) := by
  obtain ⟨π,p,F,v,rfl⟩ := realized h
  simp only [Layer,stack_len,List.length_append]
  refine ⟨by omega,?_⟩
  intro t lt ge
  have height := heights_std h (t := t) (by simp only [List.length_append];exact lt) ge
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ge
  rw [columns,List.length_map] at lt
  have l : j < F.cols.length := by omega
  exact ⟨v.row src l,v.continuous src l,height,v.host src l⟩

theorem inspect_std {E : BTBMS.Forest} (src : BTBMS.Scan.InL E) : Inspect StdM (encode (enc E)) := by
  constructor
  · have h := listed_std (root_mem (enc E))
    have eq : Expr.ofColumns (enc E).columns = enc E := by
      cases E;rw [columns,enc_node];rfl
    simpa only [stackCode,eq,show StdM.zero = 0 from rfl] using h
  intro j h
  rw [len_std,index_cells,List.length_map] at h
  simp only [get_std,index_cells,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem h,
    Option.map_some,Option.getD_some,ticket,← show StdM.pair = Nat.pair from rfl,StdM.left_pair,StdM.right_pair]
  exact layer_std src (List.getElem_mem h)

def physicalAudit (m : Nat) : Extra m where
  check R x := Inspect R x
  pr := inspect_pr
  std := by
    intro x h
    obtain ⟨E,rfl,s,_⟩ := R5WColors.descendants h
    exact inspect_std (BTBMS.Closure.std_inL s)
end
end R5WHistory
