import R5WKeysRefs
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5WKeys
open R5WInternal R5WCode R5WHistory Encodable Denumerable OneY.PairPTO.ACA
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank
open scoped R5WCode
noncomputable section
variable {E F : Forest} {π : Route} {p : Line} {j i : ℕ} {c : Col} {e : Cell} {w : Token}
  (v : Context E π p F) (src : InL E) (hc : F.cols[j]? = some c) (he : c[i]? = some e)
include v src hc he

theorem nested_prior (h : w ∈ traverse (enc e.2)) (tag : w.1 = 2) (l : ¬p.length+j < w.2) :
    ∃ a < p.length+j, w.2 = a+1 ∧ Prior StdM (lineCode p F) (p.length+j) (p.length+j) a := by
  obtain ⟨⟨⟨ρ,t⟩,n⟩,r,u,g⟩ := references _ _ h tag
  let o : ColAddr := ⟨π,j⟩
  let b : ColAddr := ⟨π ++ (j,i)::ρ,t⟩
  have atX : E.entryAt ⟨b,n⟩ = some r := by
    simp only [Tree.entryAt,Tree.colAt,b,Tree.forestAt_append,v.atF,Option.bind_some]
    change F.entryAt ⟨⟨(j,i)::ρ,t⟩,n⟩ = some r
    cases F;rw [Tree.cols] at hc
    rw [entryAt_cons_D3,hc,Option.bind_some,he];exact u
  have par : (parents E b)[n]? = some r.1 := by rw [parents_getElem?,atX];rfl
  have mem : o ∈ E.colAddrs := (Tree.mem_colAddrs_iff ..).mpr (by rw [v.current hc];rfl)
  have q := mem_colAddrs_of_parents par
  have mb : b ∈ blockCols E o := (R5KRank.inner_iff (a := o) (j := j) (m := i) (xs := ρ) src rfl q).mpr
    ⟨le_rfl,row_stop src mem⟩
  have lt : r.1 < p.length+j := by omega
  refine ⟨_,lt,g,?_⟩
  have old := R5KRank.support src mb par (by rw [show o.num 0 = _ from v.number j];exact lt) (by
    intro eq;have y := congrArg (fun z => z.path.length) eq;simp [b,o] at y)
  rw [← v.number j]
  exact prior_std (v.visible (List.getElem?_eq_some_iff.mp hc).1) src le_rfl
    (by rw [v.current hc,v.number,← get_std]; exact stack_get (v.look hc)) (fun _ _ => rfl) old

theorem ref_std (k : ℕ) (l : k < len StdM (expr StdM (encode (enc e.2)))) :
    Ref StdM (lineCode p F) (p.length+j) (get StdM (expr StdM (encode (enc e.2))) k) := by
  simp only [expr,compute_std,ofNat_encode,len_std,get_std,spool_cells,List.length_map] at l ⊢
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem l,Option.map_some,Option.getD_some]
  have h := List.getElem_mem l
  generalize (traverse (enc e.2))[k] = a at *
  change Ref StdM (lineCode p F) (p.length+j) (StdM.pair a.1 a.2)
  simp only [Ref,StdM.left_pair,StdM.right_pair,show StdM.S = Nat.succ from rfl,
    show StdM.one = 1 from rfl,show StdM.zero = 0 from rfl]
  by_cases z : a.1 = 2
  · exact .inl ⟨z,or_iff_not_imp_left.mpr (nested_prior v src hc he h z)⟩
  exact .inr ⟨z,(plain_traverse _ a h).resolve_left z⟩

omit hc he in
theorem refs_std (l : j < F.cols.length) : Refs StdM (lineCode p F) (p.length+j) := by
  intro i bound
  have h := List.getElem?_eq_getElem l
  have eq := stack_get (v.look h)
  rw [show get StdM (lineCode p F) (p.length+j) = _ from eq] at bound ⊢
  rw [len_col] at bound
  rw [first_height _ _ bound]
  have u : i < F.cols[j].length := by rw [entries,List.length_map] at bound;exact bound
  simp only [entries,List.getElem_map,R4Validity.cell]
  exact ref_std v src h (List.getElem?_eq_getElem u)

omit v hc he in
theorem profile_std : Profile StdM (encode (enc E)) := by
  intro k h
  rw [len_std,index_cells,List.length_map] at h
  simp only [get_std,index_cells,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem h,
    Option.map_some,Option.getD_some,ticket,← show StdM.pair = Nat.pair from rfl,StdM.left_pair,StdM.right_pair]
  obtain ⟨π,p,F,v,u⟩ := realized (List.getElem_mem h)
  rw [u]
  simp only [stack_len,List.length_append]
  intro t lt lo
  rw [columns,List.length_map] at lt
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp lo)
  exact refs_std v src (j := j) (by omega)

def profile (m : Nat) : Extra m where
  check B := Profile B
  pr := profile_pr
  std := by
    intro x h
    obtain ⟨E,rfl,s,_⟩ := R5WColors.descendants h
    exact profile_std (std_inL s)
end
end R5WKeys
