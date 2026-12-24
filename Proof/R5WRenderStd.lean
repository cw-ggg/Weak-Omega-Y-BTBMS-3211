import R5WRenderSupport
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WRender
open R5WInternal R5WCode TBMS.Native Encodable Denumerable OneY.PairPTO.ACA
open R5WKeys (column expr Token Tape spool spool_cells traverse traverse_eq tape)
open scoped R5WCode R5WBlocks.Standard
noncomputable section
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank R5WBodies
open R5WHistory R5WPool R5WBranches
open R5WChanges (rowAt whole_std suffix)
variable {E F : Forest} {π : Route} {p : Line} {i j k : ℕ}
  (src : InL E) (v : Context E π p F) (l : i < F.cols.length)
include src v l

theorem entire_std (k : ℕ) : entire StdM (lineCode p F) (p.length+i) k = R5WBranches.code (residual E ⟨π,i⟩ k) := by
  rw [entire,rowAt v l,R5WChanges.suffix,compute_std,show StdM.pair = Nat.pair from rfl,Nat.unpair_pair,
    ofNat_encode,entries,← List.map_drop]
  exact whole_std src v l _

theorem covered_std (keep : StdM.zero < k ∨ StdM.right (get StdM (encode (R4Validity.col F.cols[i])) StdM.zero) ≠ StdM.zero) :
    Covered StdM (lineCode p F) (p.length+i) (R5WBranches.code (residual E ⟨π,i⟩ k)) := by
  rw [Covered,expr,R5WBranches.code,compute_std,ofNat_encode]
  intro j hj w a
  obtain ⟨u,hu,e⟩ := at_spool _ hj
  change w = StdM.pair u.1 u.2 at e
  rw [e,StdM.left_pair] at a
  obtain ⟨b,x,atX,h⟩ := points _ _ hu a
  rw [e,StdM.right_pair,h]
  refine ⟨x.1,Nat.lt_succ_self _,rfl,fun lt => ?_⟩
  have here := v.current (List.getElem?_eq_getElem l)
  rw [← v.number] at lt ⊢
  refine prior_std (v.visible l) src (o := ⟨π,i⟩) le_rfl ?_ (fun _ _ => rfl)
    (belongs src (R5WBranches.mem v l) b x atX ?_ lt)
  · rw [here,v.number,← get_std];exact rowAt v l
  intro n h par
  exact kept_std here par (keep.imp_left fun q => q.trans_le h)

theorem body_std (k : ℕ) (pos : 0 < j) :
    (j < len StdM (R5WBranches.code (residual E ⟨π,i⟩ k)) ↔ present StdM (site StdM (R5WBranches.code F) p.length i) j) ∧
    (j < len StdM (R5WBranches.code (residual E ⟨π,i⟩ k)) →
      get StdM (R5WBranches.code (residual E ⟨π,i⟩ k)) j = get StdM (R5WBranches.code F) (i+j)) := by
  have row (c : BTBMS.Column) : (residual E ⟨π,i⟩ k).cols[j]? = some c ↔
      (⟨π,i+j⟩ : ColAddr) ∈ blockCols E ⟨π,i⟩ ∧ E.colAt ⟨π,i+j⟩ = some c := by
    rw [← R5WBranches.body_row (a := ⟨π,i⟩) src pos]
    cases j with
    | zero => omega
    | succ j => rfl
  rw [present_iff src v l,R5WBranches.length]
  have actual (h : j < (residual E ⟨π,i⟩ k).cols.length) := (row _).mp (List.getElem?_eq_getElem h)
  constructor
  · refine ⟨fun h => ((row_iff src).mp (actual h).1).2,fun h => ?_⟩
    have mem : (⟨π,i+j⟩ : ColAddr) ∈ blockCols E ⟨π,i⟩ := (row_iff src).mpr ⟨Nat.le_add_right _ _,h⟩
    obtain ⟨c,g⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff ..).mp (block_mem.mp mem).1)
    exact (List.getElem?_eq_some_iff.mp ((row c).mpr ⟨mem,g⟩)).1
  intro h
  have e := (actual h).2
  rw [Tree.colAt,v.atF,Option.bind_some] at e
  obtain ⟨b,q⟩ := List.getElem?_eq_some_iff.mp e
  rw [cellAt h,cellAt b,q]

theorem layout_std {z : ℕ} (y : word StdM z = R5WBranches.code F) (b : base StdM z = p.length)
    (r : col StdM z = i) (k j : ℕ) : Layout StdM z k j (R5WBranches.code (residual E ⟨π,i⟩ k)) := by
  have pos : 0 < (residual E ⟨π,i⟩ k).cols.length := by simp [residual,rtF_G5,Tree.cols]
  have root : get StdM (R5WBranches.code (residual E ⟨π,i⟩ k)) StdM.zero =
      encode (R4Validity.col (F.cols[i].drop k)) := by
    rw [show StdM.zero = 0 from rfl,cellAt pos]
    simp only [residual,rtF_G5,Tree.cols,List.getElem_cons_zero,List.getD_eq_getElem?_getD,
      R5KRank.rows,List.getElem?_take_of_lt (row_stop src (R5WBranches.mem v l)),v.atF,
      Option.getD_some]
    simp only [Tree.cols] at l
    rw [List.getElem?_eq_getElem l];rfl
  have c : R5WFreeze.row StdM z = encode (R4Validity.col F.cols[i]) := by
    rw [R5WFreeze.row,y,r,cellAt l]
  rw [Layout,root,c,add_std]
  refine ⟨by rw [R5WBranches.length];exact pos,?_,?_,?_⟩
  · simp only [len_col,entries,List.length_map,List.length_drop];omega
  · rw [len_col]
    intro h
    have l' : k+j < (R4Validity.col F.cols[i]).entries.length := by
      simp only [entries,List.length_map,List.length_drop] at h ⊢;omega
    rw [get_col _ _ h,get_col _ _ l']
    simp only [entries,List.getElem_map,List.getElem_drop]
  intro h
  have e : loc StdM z = site StdM (R5WBranches.code F) p.length i := by
    rw [← y,← b,← r];unfold site R5WBranches.word base R5WBranches.col layer bottom;rw [StdM.pair_unpair,StdM.pair_unpair]
  have w := body_std src v l k h
  rw [e]
  refine ⟨w.1,fun h => ?_⟩
  rw [w.2 h,R5WKeys.sheet,e]
  simp only [R5WBlocks.colAt,raw,layer,site,StdM.left_pair,StdM.right_pair,add_std]
end
end R5WRender
