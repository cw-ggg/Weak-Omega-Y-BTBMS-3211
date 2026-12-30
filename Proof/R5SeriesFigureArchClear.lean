import R5SeriesFigureArchSeat

/-! 逐位恢复完整闭段的指标，内空列按新出口还原。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}
open Affine (num num_take)
open BTBMS (Forest Tree)
open BTBMS.Scan (treeMap_map treeMap_id treeMapCols_eq_map)

def takeY (s t : List ℕ) :=
  t.take (edge t.length (s.length+1) (fun i => decide (num t i < 5)))

def takeB (s t : Forest) :=
  Project.cutB t (edge t.cols.length (s.cols.length+1) (small t s.cols.length))

def outY (s t : List ℕ) := s.take 2 ++ ((takeY s t).drop (s.length+1)).map (· - 3)

def outB (s t : Forest) := pullB (s.cols.length+1) s.cols.length (takeB s t)

theorem clearY (s : Data) (f : Short K q) (j : ℕ) (g : s.1.length + 1 ≤ j) (h : j < (roof s q).1.length) :
    5 ≤ num (roof s q).1 j := by
  have l0 : (four s).1.length = s.1.length+1 := by rw [four,List.length_append];rfl
  rw [roof,List.length_append,List.length_map,List.length_drop,l0] at h
  have k0 : 2+(j-(s.1.length+1)) < q.1.length := by omega
  have k := (Zero.lower f).2.2.2 _ (by omega) k0
  rw [roof,num,List.getElem?_append_right (by omega),l0,List.getElem?_map,List.getElem?_drop,
    List.getElem?_eq_getElem k0,Option.map_some,Option.getD_some]
  rw [num,List.getElem?_eq_getElem k0,Option.getD_some] at k;omega

theorem clearB (f : Holds K s q) : ClearB (width s+1) (width s) (roof s q).2 := by
  intro i l c g
  have k : (cols (four s)).length = width s+1 := by rw [Fall.four_cols,List.length_append];rfl
  change (cols (roof s q))[i]? = some c at g
  rw [f.columns,List.getElem?_append_right (by omega),List.getElem?_map] at g
  obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp g
  apply port_bound (Nat.lt_succ_self _)
  rw [cols,R4Validity.columns,List.getElem?_map] at h
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
  intro n b;rw [R4Validity.entries] at b
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp b;exact Nat.succ_pos _

theorem undoY (a0 : Short K s) (d0 : Short K q) (e : takeY s.1 t.1 = (roof s q).1) : outY s.1 t.1 = q.1 := by
  have v : (four s).1.length = s.1.length+1 := by rw [four,List.length_append];rfl
  have h : s.1.take 2 = q.1.take 2 := (Zero.lower a0).2.2.1.trans (Zero.lower d0).2.2.1.symm
  rw [outY,e,h,← v,roof,List.drop_left,List.map_map,show (fun x : ℕ => x-3) ∘ (· + 3) = id by funext;exact Nat.add_sub_cancel _ _,
    List.map_id,List.take_append_drop]

theorem undoB (e : takeB s.2 t.2 = (roof s q).2) : outB s.2 t.2 = q.2 := by
  let j := width s+1
  let r := width s
  have w : ((four s).2.cols.take j).length = j := by
    rw [List.length_take,four,Tree.cols,List.length_append,List.length_singleton]
    simp only [j,Nest.Floor.wide,min_self]
  have g : Tree.node (((BTBMS.Scan.shift 0 j q.2).cols.map (fill r)).map (stripPort r)) = BTBMS.Scan.shift 0 j q.2 := by
    cases q.2
    rw [BTBMS.Scan.shift,Tree.map,Tree.cols,treeMapCols_eq_map,List.map_map,List.map_map]
    apply congrArg Tree.node
    apply List.map_congr_left;exact fun c _ => strip_fill (Nat.lt_succ_self _) c
  have f : (fun a => a-j) ∘ BTBMS.shiftVal 0 j = id := by funext a;simp [BTBMS.shiftVal]
  rw [outB,e,← Nest.Floor.wide];change pullB j r (placeB j r (four s).2 q.2) = _
  rw [pullB,placeB,Tree.cols,List.drop_append_of_le_length w.ge,List.drop_eq_nil_of_le w.le,List.nil_append,
    g,BTBMS.Scan.shift,treeMap_map,f,treeMap_id]

end R5Series.Figure.Gate.Arch
