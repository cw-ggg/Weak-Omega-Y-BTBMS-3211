import R5SeriesFigureAxis

/-! 局部层级读码及两种出口的逆移。 -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace R5Series.Figure.Nest
open Affine (num num_take)
open BTBMS (Forest Tree)
open BTBMS.Scan (shift treeMap_map treeMap_id treeMapCols_eq_map treeMapCol_eq_map)
variable {δ τ : Bool} {K j i : ℕ} {p q : Data}

theorem Axis.length (b : Axis K τ j p) (t : Local K q) : (place τ j p q).1.length = j+q.1.length := by
  have l := t.length
  rw [place,mountY,Affine.step,List.length_append,b.len,List.length_map,List.length_drop];omega

theorem Local.columns (t : Local K q) : 1 < q.2.cols.length ∧ ∃ cs, q.2 = .node ([] :: cs) := by
  obtain ⟨v,z,rfl,l⟩ := t
  obtain ⟨a,cs,e,_⟩ := l.ready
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

theorem Axis.measure (b : Axis K τ j p) (t : Local K q) :
    (place τ j p q).2.cols.length = j + q.2.cols.length := by
  have d := (b.size).2
  obtain ⟨_,cs,e⟩ := t.columns
  rw [place,e,shift,Tree.map,treeMapCols_eq_map,Tree.cols,List.length_append,List.length_take,
    d,List.length_cons,Tree.cols,List.length_tail,List.length_map,Tree.cols,List.length_cons];omega

theorem Axis.pull_B (b : Axis K τ j p) (t : Local K q) : pullB j (place τ j p q).2 = q.2 := by
  have w : (p.2.cols.take j).length = j := by rw [List.length_take,(b.size).2];omega
  have h : Tree.map (fun a => a-j) (shift 0 j q.2) = q.2 := by
    rw [shift,treeMap_map]
    have f : (fun a => a-j) ∘ BTBMS.shiftVal 0 j = id := by funext a;simp [BTBMS.shiftVal]
    rw [f,treeMap_id]
  have e : shift 0 j q.2 = .node ([] :: (shift 0 j q.2).cols.tail) := by
    obtain ⟨_,cs,v⟩ := t.columns
    rw [v,shift,Tree.map,treeMapCols_eq_map,List.map_cons,treeMapCol_eq_map];rfl
  rw [pullB,place,Tree.cols,← List.drop_drop,List.drop_append_of_le_length w.ge,
    List.drop_eq_nil_of_le w.le,List.nil_append,List.drop_succ_cons,List.drop_zero,← e]
  exact h

theorem Axis.undo_Y (b : Axis K τ j p) (t : Local K q) : undoY (place τ j p q).1 j = p.1 := by
  have w := b.len
  have z := b.high
  have a := t.length
  have n := t.root
  rw [num,List.getElem?_eq_getElem (by omega),Option.getD_some] at n
  rw [undoY,place,mountY,Affine.step,List.take_append_of_le_length w.ge,
    List.take_of_length_le w.le,List.getElem?_append_right w.le,w,Nat.sub_self,List.getElem?_map,
    List.getElem?_drop,Nat.add_zero,List.getElem?_eq_getElem (by omega),Option.map_some,
    Option.getD_some,n]
  rw [show 2+num p.1 (j+2)-3+1=num p.1 (j+2) by omega];exact b.all

theorem Axis.pull_Y (b : Axis K τ j p) (t : Local K q) :
    pullY j (place τ j p q).1 = q.1 := by
  have w := b.len
  have z := b.high
  have eq : p.1.take 2 = q.1.take 2 := by
    have v := congrArg (List.take 2) ((b.inner.header).trans t.header.symm)
    rw [List.take_take,List.take_take] at v;exact v
  have g : (fun a => a+3-num p.1 (j+2)) ∘ (fun a => a+num p.1 (j+2)-3) = id := by
    funext a;simp only [Function.comp_apply,id_eq];omega
  rw [pullY,b.undo_Y t,place,mountY,Affine.step,List.take_append_of_le_length (by omega : 2 ≤ (p.1.take (j+2)).length),
    List.take_take,min_eq_left (by omega),eq,List.drop_append_of_le_length w.ge,
    List.drop_eq_nil_of_le w.le,List.nil_append,List.map_map,g,List.map_id,List.take_append_drop]

theorem Power.tier_row (K m : ℕ) : tierB (Power.row K m).2 = K := by
  have t := (good_seed K 0).tier.2
  rw [Power.zero_row,Power.raw_row] at t
  rw [Power.raw_row]
  have h (m : ℕ) : tierB (orow (K+1) m).val.val = Program.readHeader (Ord.slot (K+1)) := by
    change Program.readHeader (((R5PointAnchor.code (orow _ _)).columns[1]?).getD .nil) = _
    rw [orow,Ord.M_children,List.getElem?_append_left (by rw [Ord.Jcols];simp),Ord.Jcols];rfl
  exact (h m).trans ((h 0).symm.trans t)

theorem Power.tier_root (K : ℕ) : tierB (Power.root K).2 = K := by
  have t := (good_seed K 0).tier.2
  rw [raw_seed,Ord.Vstart] at t
  change Program.readHeader (((R5PointAnchor.code (Ord.Jk _)).columns[1]?).getD .nil) = _ at t
  rw [Ord.Jcols] at t
  change Program.readHeader (((R5PointAnchor.code (R5TriProbe.node (K+1))).columns[1]?).getD .nil) = _
  rw [Ord.node_eq];exact t

theorem Axis.tier (b : Axis K τ j p) : tierB p.2 = K := by
  cases b with
  | base m => exact Power.tier_row _ _
  | site a r =>
    obtain ⟨k,w⟩ := a.path
    exact w.good.tier.2.trans (w.good.tier.1.symm.trans r)

theorem Axis.tier_place (b : Axis K τ j p) (q : Data) : tierB (place τ j p q).2 = K := by
  have w := b.wide
  rw [← b.tier,tierB,tierB,place,R4Validity.columns,R4Validity.columns,Tree.cols,
    List.getElem?_map,List.getElem?_map,List.getElem?_append_left (by rw [List.length_take,b.size.2];omega),
    List.getElem?_take_of_lt (by omega)]

theorem Block.tier (t : Block K δ q) : tierB q.2 = K := by
  cases t with
  | ground => exact Power.tier_root _
  | cap => exact Power.cap_tier _
  | row m => exact Power.tier_row _ _
  | figure a => exact a.good.tier.2
  | @raise m q _ _ => exact (Axis.base (K:=K) m).tier_place q
  | @attach _ _ _ q b r _ _ => exact (Axis.site b r).tier_place q

end R5Series.Figure.Nest
