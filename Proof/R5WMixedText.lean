import R5WMixedAudit

/-! The residual program reads the root after the one-empty cut, then all
body columns through the exact block boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5WMixed
open R5WCode R5WInternal R5WPool R5WBranches R5WHistory Encodable Denumerable Classical
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank R5WBodies
open R5WSiblings (pad pad_lt_iff)
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {E F : Forest} {π : Route} {p : Line} {i : Nat} {a : ColAddr}

abbrev here (F : Forest) (p : Line) (i : Nat) := site StdM (code F) p.length i
abbrev rest (E : Forest) (a : ColAddr) := (rows E a).drop (a.col+1)

theorem slice_head (src : InL E) (v : Context E π p F) (hi : i < F.cols.length) :
    slice E ⟨π,i⟩ = .node (F.cols[i] :: rest E ⟨π,i⟩) := by
  have atI : (rows E ⟨π,i⟩)[i]? = some F.cols[i] := by
    rw [R5KRank.rows,List.getElem?_take_of_lt (row_stop src (mem v hi)),v.atF]
    exact List.getElem?_eq_getElem hi
  obtain ⟨l,h⟩ := List.getElem?_eq_some_iff.mp atI
  rw [slice_eq,List.drop_eq_getElem_cons l,h]

def cut (z : Nat) (c : Column) := if Bare StdM z then c.tail else c

theorem text_eq (src : InL E) (v : Context E π p F) (hi : i < F.cols.length) :
    text (here F p i) = pad (enc ((Tree.node
      (cut (here F p i) F.cols[i] :: rest E ⟨π,i⟩)).map (freeze (p.length+i)))).columns := by
  apply congrArg toLex
  funext k
  simp only [columns,Tree.map,Tree.cols,treeMapCols_eq_map,List.getElem?_map,here,present_iff src v hi]
  cases k with
  | zero =>
    have l : i+0 < stop E ⟨π,i⟩ := row_stop src (mem v hi)
    rw [if_pos l]
    simp only [List.getElem?_cons_zero,Option.map_some,value,number,bottom,
      R5WBlocks.colAt,raw,layer,site,StdM.left_pair,StdM.right_pair,add_std,Nat.add_zero,
      cellAt hi,show StdM.zero = 0 from rfl,cut]
    by_cases h : Bare StdM (StdM.pair (StdM.pair (code F) p.length) i) <;>
      simp only [h,true_and,and_false,if_false,if_true,tail_std,norm_std,norm_col,ofNat_encode] <;> rfl
  | succ k =>
    rw [List.getElem?_cons_succ]
    have row (c : Column) : (rest E ⟨π,i⟩)[k]? = some c ↔
        (⟨π,i+(k+1)⟩ : ColAddr) ∈ blockCols E ⟨π,i⟩ ∧ E.colAt ⟨π,i+(k+1)⟩ = some c := by
      rw [← slice_row src,slice_head src v hi,Tree.cols,List.getElem?_cons_succ]
    cases e : (rest E ⟨π,i⟩)[k]? with
    | none =>
      have no : ¬ i+(k+1) < stop E ⟨π,i⟩ := by
        intro l
        have m : (⟨π,i+(k+1)⟩ : ColAddr) ∈ blockCols E ⟨π,i⟩ :=
          (row_iff src).mpr ⟨Nat.le_add_right _ _,l⟩
        obtain ⟨t,g⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff ..).mp (block_mem.mp m).1)
        have f := (row t).mpr ⟨m,g⟩
        rw [e] at f;contradiction
      rw [if_neg no];rfl
    | some c =>
      obtain ⟨m,g⟩ := (row _).mp e
      rw [Tree.colAt,v.atF,Option.bind_some] at g
      obtain ⟨l,eq⟩ := List.getElem?_eq_some_iff.mp g
      simp only [if_pos ((row_iff src).mp m).2,value,number,bottom,R5WBlocks.colAt,raw,layer,
        site,StdM.left_pair,StdM.right_pair,add_std,show StdM.zero = 0 from rfl,
        Nat.succ_ne_zero,false_and,if_false,cellAt l,eq,norm_std,norm_col,ofNat_encode,Option.map_some]
      rfl
end
end R5WMixed
