import R5WBranchesSlice
import R5WPoolLocal
import R5WSiblingsText

/-! The window on a local word is the actual first-parent interval. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WBranches
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank R5WHistory R5WBodies
open R5WCode R5WInternal Encodable R5WPool
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {E F : Forest} {π : Route} {p : Line} {i j k : Nat}

theorem mem (v : Context E π p F) (l : i < F.cols.length) :
    (⟨π,i⟩ : ColAddr) ∈ E.colAddrs := (Tree.mem_colAddrs_iff E _).mpr
      (Option.isSome_iff_exists.mpr ⟨_,v.current (List.getElem?_eq_getElem l)⟩)

theorem high_iff (v : Context E π p F) (l : j < F.cols.length) :
    (StdM.zero < len StdM (get StdM (code F) j) ∧
      p.length+i < StdM.left (get StdM (get StdM (code F) j) StdM.zero)) ↔
      ∃ q, (parents E ⟨π,j⟩)[0]? = some q ∧ p.length+i ≤ q := by
  rw [cellAt l,parents,v.current (List.getElem?_eq_getElem l)]
  generalize F.cols[j] = c
  cases c with
  | nil => simp [len_col,entries]
  | cons e es =>
    rw [get_col _ _ (by simp [entries,show StdM.zero = 0 from rfl])]
    simp only [len_col,entries,List.map_cons,cell,show StdM.zero = 0 from rfl,List.getElem_cons_zero]
    rw [show StdM.left (encode (e.1+1,enc e.2)) = e.1+1 from StdM.left_pair _ _]; simp

theorem window (src : InL E) (v : Context E π p F) (hi : i < F.cols.length)
    (l : j < F.cols.length) (ij : i ≤ j) :
    (∀ r < j+1, i < r → ∃ q, (parents E ⟨π,r⟩)[0]? = some q ∧ p.length+i ≤ q) ↔
      j < stop E ⟨π,i⟩ := by
  constructor
  · intro h
    induction j with
    | zero => exact (show 0 ≤ i by omega).trans_lt (row_stop src (mem v hi))
    | succ j ih =>
      rcases ij.eq_or_lt with rfl|lt
      · exact row_stop src (mem v hi)
      have prev := ih (by omega) (by omega) (fun r u => h _ (by omega))
      obtain ⟨q,f,g⟩ := h (j+1) (by omega) lt
      have low := parent_lt_num src.1 f
      obtain ⟨z,res⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff ..).mpr ⟨Nat.zero_le _,low⟩)
      have edge : up E ⟨π,j+1⟩ = some z := by rw [up,f,Option.bind_some,res]
      have a : (⟨π,j⟩ : ColAddr) ∈ blockCols E ⟨π,i⟩ := (row_iff src).mpr ⟨by dsimp;omega,prev⟩
      have b := under_of_le (block_mem.mp a).2 (before_under src (mem v l) edge)
        (by rw [v.number,ColAddr.resolve_num res];exact g)
      exact ((row_iff (a := ⟨π,i⟩) src).mp (block_mem.mpr ⟨mem v l,.head edge b⟩)).2
  intro last r rj ir
  have a : (⟨π,r⟩ : ColAddr) ∈ blockCols E ⟨π,i⟩ := (row_iff src).mpr ⟨ir.le,by omega⟩
  rcases Relation.ReflTransGen.cases_head (block_mem.mp a).2 with e|⟨z,edge,u⟩
  · exact (ir.ne' (congrArg ColAddr.col e)).elim
  obtain ⟨q,f,res⟩ := Option.bind_eq_some_iff.mp edge
  exact ⟨q,f,by rw [← v.number,← ColAddr.resolve_num res];exact Under.le u⟩

theorem present_iff (src : InL E) (v : Context E π p F) (hi : i < F.cols.length) :
    present StdM (site StdM (code F) p.length i) k ↔ i+k < stop E ⟨π,i⟩ := by
  have upper (h : i+k < stop E ⟨π,i⟩) : i+k < F.cols.length := by
    have m : (⟨π,i+k⟩ : ColAddr) ∈ blockCols E ⟨π,i⟩ := (row_iff src).mpr ⟨Nat.le_add_right _ _,h⟩
    have t := (Tree.mem_colAddrs_iff ..).mp (block_mem.mp m).1
    simpa [Tree.colAt,v.atF] using t
  simp only [present,number,bottom,layer,raw,site,StdM.left_pair,StdM.right_pair,add_std,length]
  by_cases l : i+k < F.cols.length
  · rw [and_iff_right l]
    by_cases e : R5WBlocks.roots.sees StdM (code F) i
    · simp only [e,true_and,not_true,false_and,or_false]
      have emp := (R5WSiblings.root_iff hi).mp e
      have atC := v.current ((R5WSiblings.get_outer F i).symm.trans emp)
      cases π using List.reverseRecOn with
      | nil =>
        have eq : E = F := by simpa [Tree.forestAt] using v.atF
        subst F;exact R5WSiblings.active_iff src emp k
      | append_singleton π x =>
        let a : EntryAddr := ⟨⟨π,x.1⟩,x.2⟩
        have h := height_row src a (j := i) (mem v hi)
        rcases Relation.ReflTransGen.cases_head h with t|⟨_,edge,_⟩
        · have := congrArg (fun c => c.path.length) t; simp [a,EntryAddr.heightPath] at this
        change up E ⟨π ++ [x],i⟩ = _ at edge
        simp [up,parents,atC] at edge
    simp only [e,false_and,not_false_eq_true,true_and,false_or]
    rw [← window src v hi l (Nat.le_add_right _ _)]
    exact forall_congr' fun r => forall_congr' fun u => forall_congr' fun _ => high_iff v (by
      change r < i+k+1 at u; omega)
  exact iff_of_false (fun h => l h.1) (mt upper l)
end
end R5WBranches
