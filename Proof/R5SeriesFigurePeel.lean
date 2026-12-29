import R5SeriesFigureInject

/-! 从代换结果的任一侧恢复外层母项及内层原始输入。 -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace R5Series.Figure.Nest
open Affine (num num_take)
open BTBMS (Forest Tree)
open BTBMS.Scan (shift treeMap_map treeMap_id treeMapCols_eq_map treeMapCol_eq_map)
variable {K j i : ℕ} {p q : Data}

def pullY (j : ℕ) (s : List ℕ) : List ℕ :=
  s.take 2 ++ (s.drop (j+2)).map (fun a => a+3-num (undoY s j) (j+2))

def pullB (j : ℕ) (x : Forest) : Forest :=
  Tree.map (fun a => a-j) (.node ([] :: x.cols.drop (j+1)))

theorem LastSize (b : Last j p) : p.1.length = j+2+1 ∧ p.2.cols.length = j+1 := by
  obtain ⟨_,t⟩ := b.path
  have h := b.len;rw [width,cols,R4Validity.columns,List.length_map] at h
  exact ⟨by rw [t.good.len,b.len],h⟩

theorem prefix_len (b : Last j p) : (p.1.take (j+2)).length = j+2 := by
  rw [List.length_take,(LastSize b).1];omega

theorem length (b : Last j p) (t : Matched K q) : (plug j p q).1.length = j+q.1.length := by
  have l := t.length
  rw [plug,mountY,Affine.step,List.length_append,prefix_len b,List.length_map,List.length_drop];omega

theorem columns (t : Matched K q) : 1 < q.2.cols.length ∧ ∃ cs, q.2 = .node ([] :: cs) := by
  obtain ⟨v,z,rfl,l⟩ := t
  obtain ⟨a,cs,e,_⟩ := l.fixed.ready
  have u := R4Validity.columns z.val.val
  change (R5PointAnchor.code z).columns = _ at u
  rw [u,List.length_map] at a
  rw [u] at e
  refine ⟨a,?_⟩
  change ∃ cs, z.val.val = .node ([] :: cs)
  generalize z.val.val = data at e ⊢
  cases data with
  | node vs =>
    cases vs with
    | nil => contradiction
    | cons c vs =>
      simp only [Tree.cols,List.map_cons,List.cons.injEq] at e
      rw [(R4Validity.col_nil _).mp e.1];exact ⟨_,rfl⟩

theorem measure (b : Last j p) (t : Matched K q) :
    (plug j p q).2.cols.length = j + q.2.cols.length := by
  have d := (LastSize b).2
  obtain ⟨_,cs,e⟩ := columns t
  rw [plug,mountB,e,shift,Tree.map,treeMapCols_eq_map,Tree.cols,List.length_append,List.length_take,
    d,List.length_cons,Tree.cols,List.length_tail,List.length_map,Tree.cols,List.length_cons];omega

theorem undo_B (b : Last j p) (q : Data) : undoB (plug j p q).2 j = p.2 := by
  have e := (b.ordinary 0).2
  rw [b.zero,undoB,cut,Tree.cols,List.take_take,min_self] at e
  have w : (p.2.cols.take j).length = j := by rw [List.length_take,(LastSize b).2];omega
  rw [undoB,plug,mountB,Tree.cols,List.take_append_of_le_length w.ge,List.take_of_length_le w.le];exact e

theorem pull_B (b : Last j p) (t : Matched K q) : pullB j (plug j p q).2 = q.2 := by
  have w : (p.2.cols.take j).length = j := by rw [List.length_take,(LastSize b).2];omega
  have h : Tree.map (fun a => a-j) (shift 0 j q.2) = q.2 := by
    rw [shift,treeMap_map]
    have f : (fun a => a-j) ∘ BTBMS.shiftVal 0 j = id := by funext a;simp [BTBMS.shiftVal]
    rw [f,treeMap_id]
  have e : shift 0 j q.2 = .node ([] :: (shift 0 j q.2).cols.tail) := by
    obtain ⟨_,cs,v⟩ := columns t
    rw [v,shift,Tree.map,treeMapCols_eq_map,List.map_cons,treeMapCol_eq_map];rfl
  rw [pullB,plug,mountB,Tree.cols,← List.drop_drop,List.drop_append_of_le_length w.ge,
    List.drop_eq_nil_of_le w.le,List.nil_append,List.drop_succ_cons,List.drop_zero,← e]
  exact h

theorem high (a : Reach K p) (l : 2 ≤ i) (u : i < width p) : 4 ≤ num p.1 (i+2) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases l.eq_or_lt with t|t
    · rw [← t,← num_take _ (by decide : 2+2 < 5),Digit.char_header a];exact le_rfl
    have b := a.good.len
    have e := Digit.formula a (by omega) u
    rw [num,e,List.getElem?_eq_getElem (by omega),Option.map_some]
    have h := ih (by omega) (by omega)
    rw [num,List.getElem?_eq_getElem (by omega)] at h
    exact h.trans (Nat.le_add_right _ _)

theorem last_high (b : Last j p) : 4 ≤ num p.1 (j+2) := by
  obtain ⟨_,a⟩ := b.path;exact high a (by have := b.wide;omega) (by rw [b.len];omega)

theorem rebuild (b : Last j p) : p.1.take (j+2) ++ [num p.1 (j+2)] = p.1 := by
  have w := (LastSize b).1
  have h : j+2 < p.1.length := by omega
  rw [num,List.getElem?_eq_getElem h,Option.getD_some,← List.take_succ_eq_append_getElem h,← w,
    List.take_length]

theorem undo_Y (b : Last j p) (t : Matched K q) : undoY (plug j p q).1 j = p.1 := by
  have w := prefix_len b
  have z := last_high b
  have a := t.length
  have n := t.root
  rw [num,List.getElem?_eq_getElem (by omega),Option.getD_some] at n
  rw [undoY,plug,mountY,Affine.step,List.take_append_of_le_length w.ge,
    List.take_of_length_le w.le,List.getElem?_append_right w.le,w,Nat.sub_self,List.getElem?_map,
    List.getElem?_drop,Nat.add_zero,List.getElem?_eq_getElem (by omega),Option.map_some,
    Option.getD_some,n]
  rw [show 2+num p.1 (j+2)-3+1=num p.1 (j+2) by omega];exact rebuild b

theorem pull_Y (b : Last j p) (r : tierY p.1 = K) (t : Matched K q) :
    pullY j (plug j p q).1 = q.1 := by
  have w := prefix_len b
  have z := last_high b
  obtain ⟨k,a⟩ := b.path
  obtain rfl : k = K := a.good.tier.1.symm.trans r
  have eq : p.1.take 2 = q.1.take 2 := by
    have v := congrArg (List.take 2) ((Digit.char_header a).trans t.header.symm)
    rw [List.take_take,List.take_take] at v;exact v
  have g : (fun a => a+3-num p.1 (j+2)) ∘ (fun a => a+num p.1 (j+2)-3) = id := by
    funext a;simp only [Function.comp_apply,id_eq];omega
  rw [pullY,undo_Y b t,plug,mountY,Affine.step,List.take_append_of_le_length (by omega : 2 ≤ (p.1.take (j+2)).length),
    List.take_take,min_eq_left (by omega),eq,List.drop_append_of_le_length w.ge,
    List.drop_eq_nil_of_le w.le,List.nil_append,List.map_map,g,List.map_id,List.take_append_drop]

end R5Series.Figure.Nest
