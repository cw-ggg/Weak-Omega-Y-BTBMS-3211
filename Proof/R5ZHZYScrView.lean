import R5ZHZYScrStandard

/-! 统一程序读实际层表。标准世界的每个物理列与每个受检表项双向对应。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZHZYScr
open OneY.PairPTO.ACA Second R5WInternal R5WHistory R5ZHZYCover R5WCode
open BTBMS R4Validity Encodable
open scoped R5WCode
noncomputable section
variable {m b : ℕ} {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}
  {R : RawModel W} {u s t a y i v l : N} {E : Forest}

theorem listed (h : Check m b R u) (p : Listed R u a s) (lt : t < len R s) (lo : a ≤ t) :
    RowOK R m b t (get R s t) := by
  obtain ⟨j,jl,e⟩ := p
  have r := h j jl
  simp only [e,R.left_pair,R.right_pair] at r
  exact r _ lt lo

theorem seen (h : Check m b R u) (p : R5WBranches.Seen R u a y) (lt : i < len R y) :
    RowOK R m b (add R a i) (get R y i) := by
  obtain ⟨s,ls,att⟩ := p
  rw [← att.2.2 i lt]
  exact listed h ls (by rw [att.1];exact R5WBlocks.shift_strict R _ lt) (R5WBranches.base_le R _ _)

theorem walk (h : Check m b R u) (p : Inspect R u) (w : R5WBlocks.Walk R u v l)
    (lt : i < len R (R.left (R5WBlocks.node R v l))) :
    RowOK R m b (add R (R5WPool.level R v l) i) (get R (R.left (R5WBlocks.node R v l)) i) :=
  seen h (R5WBranches.walk_layer R p w) lt

theorem check_std (p : R5ZHZYPhys.P m b E) : Check m b StdM (encode (enc E)) := by
  intro j h
  rw [len_std,index_cells,List.length_map] at h
  simp only [get_std,index_cells,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem h,
    Option.map_some,Option.getD_some,ticket,← show StdM.pair = Nat.pair from rfl,StdM.left_pair,StdM.right_pair]
  obtain ⟨π,q,F,v,e⟩ := realized (List.getElem_mem h)
  rw [e]
  simp only [stack_len,List.length_append]
  intro t lt lo
  rw [columns,List.length_map] at lt
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
  have l : i < F.cols.length := by omega
  have d := List.getElem?_eq_getElem l
  rw [← List.getD_eq_getElem?_getD,← get_std,stack_get (v.look d),row_code,← v.number]
  exact ⟨p.1 _ _ (v.current d),p.2 _ _ (v.current d)⟩

theorem ledger {x : TBMS.Native.Expr} {q : Line}
    (h : Check m b StdM (encode (enc E))) (v : ∀ w ∈ views x, push q w ∈ views (enc E)) :
    ∀ p ∈ rows x, RowOK StdM m b (q.length+p.1) (encode p.2) := by
  apply (ledger_node (fun t c => RowOK StdM m b t (encode c)) _ _).mpr
  intro i c e
  have l := (List.getElem?_eq_some_iff.mp e).1
  have ls : Listed StdM (encode (enc E)) q.length (stackCode (q ++ x.columns)) := by
    simpa only [push,Nat.add_zero] using listed_std (v _ (root_mem x))
  constructor
  · have g := listed h ls (t := q.length+i) (by rw [stack_len,List.length_append];omega) (by omega)
    have z : (q ++ x.columns)[q.length+i]? = some c := by
      rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,e]
    rwa [stack_get z] at g
  intro u hu
  have child : ∀ w ∈ views u.2, push (q ++ x.columns.take (i+1)) w ∈ views (enc E) := by
    intro w hw
    rw [← push_assoc]
    exact v _ (children e hu hw)
  have z := ledger h child
  rw [List.length_append,List.length_take,min_eq_left l,← Nat.add_assoc] at z
  exact z
termination_by ec x
decreasing_by exact (lt_entry _ _ hu).trans (lt_column _ _ (List.mem_of_getElem? e))

theorem exact_std : Check m b StdM (encode (enc E)) ↔ R5ZHZYPhys.P m b E := by
  refine ⟨fun h => ?_,check_std⟩
  have w := (ledger_iff (fun t c => RowOK StdM m b t (encode c)) 0 E).mp
    (ledger (x := enc E) (q := []) h (fun _ hw => by simpa [push] using hw))
  exact ⟨fun c C e => (row_code.mp (w c C e)).1,fun c C e => (row_code.mp (w c C e)).2⟩
end
end R5ZHZYScr
