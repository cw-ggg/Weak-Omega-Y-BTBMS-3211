import R5ZStableInflateNative

/-! 实际裸价链的逐槽分类。区分同出口、时点比较及空后体。 -/
set_option maxHeartbeats 1700000
namespace R5ZStableInflate
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare
variable {x z n k i : ℕ} {R B T : Stack} {c : Column} {D F : Forest} {L : List Patch}

theorem due_bar (x z : ℕ) (h : i < n) : due (priceRow z (bar x n)) i = fee (i+1) := by
  rw [due,cutQuery,row_eq,keys_bill,fee,List.take_replicate,min_eq_left h]
  exact nu_of_noninc (sorted_fee _)

theorem exit_iff (u : Ladder 0 z R) (v : Place 1 (forest R) B c F) :
    Exit ([[]] ++ B) c i 0 ↔ B = [] ∧ i+1 = c.length := by
  constructor
  · intro e
    obtain ⟨rfl,rfl⟩ := u.first_exit v e
    have q := exit_fee e
    obtain ⟨p,a,_⟩ := e
    have l := (List.getElem?_eq_some_iff.mp (Option.map_eq_some_iff.mp a).choose_spec.1).1
    simp only [PhysBT.row,priceRow,List.length_map,bar,List.length_replicate] at l
    rw [due_bar _ _ l] at q
    rw [bar,List.length_replicate]
    exact ⟨rfl,(strictMono_nat_of_lt_succ gt).injective q⟩
  rintro ⟨rfl,h⟩
  obtain ⟨T,e,_⟩ := u.location v
  rw [(u.slot e).1] at h ⊢
  simp only [List.length_nil,Nat.add_zero,bar,List.length_replicate] at h
  refine ⟨0,?_,by simp,.stop,?_,?_⟩
  · simp [PhysBT.parent,priceRow,bar,h.symm]
  · simp [PhysBT.row,priceRow,bar,h]
  rw [List.drop_eq_nil_of_le (by simp [PhysBT.row,priceRow,bar,h])]
  simp [PhysBT.read,rest,PhysBT.row,priceRow]

theorem frozen_last (u : Complete 0 k L) (tr : Trace [] [] D L) (a : Ladder 0 z R)
    (width : z+R.length = k) (v : Place 1 (forest R) B c F) (ne : F ≠ Tree.empty) :
    F = shift 0 ([[]] ++ B).length (history D (log 0 L) (fee c.length)) := by
  obtain ⟨T,lay,y⟩ := a.location v
  obtain ⟨rfl,sub⟩ := a.slot lay
  rw [Nat.zero_add,show B.length+1=1+B.length by omega] at sub
  rw [sub.body] at y
  have pos := List.length_pos_iff.mpr (show T ≠ [] by rintro rfl;exact ne y)
  rw [lay,List.length_append,List.length_cons] at width
  obtain ⟨t,m,r⟩ := u.covers (z+B.length) (by omega) (by omega)
  have stamp : history D (log 0 L) t.fee = t.result 0 := tr.stamp m
  rw [bar,List.length_replicate,← r.fee_eq,stamp,r.next,← unpack t.new,Phys.shift_cols,y]
  apply congrArg forest
  rw [List.length_append,List.length_singleton]
  have h := r.shape.mapped (1+B.length)
  rw [Nat.zero_add] at h
  exact sub.same h (by rw [List.length_map];have := r.length;omega)

/-- 在任意真实升序履历上，未达到的已记键给出严格增长。 -/
theorem before_key {A : Stack} {b : Column} {M : Log} {H : Forest} {s Q : List Key}
    (tr : Schedule A b D M H) (m : (s,F) ∈ M) (l : Q < s) : history D M Q < F := by
  induction tr with
  | nil => contradiction
  | @more t D G H M p b u ih =>
    rcases List.mem_cons.mp m with e | m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [history_skip _ _ _ l b];exact p.undo.grow
    rcases lt_or_ge Q t with j|j
    · rw [history_skip _ _ _ j b];exact p.undo.grow.trans_le ((u.between Q).1.trans (ih m).le)
    rw [history_take _ _ _ j];exact ih m

theorem bound_iff (u : Complete 0 k L) (tr : Trace [] [] D L) (a : Ladder 0 z R)
    (width : z+R.length = k) (v : Place 1 (forest R) B c F) (slot : i < c.length) :
    PhysBT.Bound 0 D (log 0 L) ([[]] ++ B) c i F ↔ F = Tree.empty ∨ i+1 = c.length := by
  by_cases ne : F = Tree.empty
  · exact iff_of_true (by rw [ne];exact empty_le_D3 _) (.inl ne)
  rw [or_iff_right ne]
  have last := frozen_last u tr a width v ne
  obtain ⟨T,lay,y⟩ := a.location v
  have pos := List.length_pos_iff.mpr (show T ≠ [] by rintro rfl;exact ne y)
  rw [lay,List.length_append,List.length_cons] at width
  obtain ⟨t,m,r⟩ := u.covers (z+B.length) (by omega) (by omega)
  rw [(a.slot lay).1] at slot last ⊢
  simp only [bar,List.length_replicate] at slot last ⊢
  have stamp : history D (log 0 L) t.fee = t.result 0 := tr.stamp m
  rw [← r.fee_eq,stamp] at last
  have bill := due_bar (0+B.length) ([[]] ++ B).length slot
  unfold bar at bill
  rw [PhysBT.Bound,Nat.sub_zero,PhysBT.row,bill]
  constructor
  · intro h
    by_contra bad
    have l : fee (i+1) < t.fee := by rw [r.fee_eq];exact (strictMono_nat_of_lt_succ gt) (by omega)
    have f := before_key tr.moves (F:=t.result 0) (List.mem_map.mpr ⟨_,m,rfl⟩) l
    exact h.not_gt (last.symm ▸ (shift_lt_shift 0 _).mpr f)
  intro eq;rw [eq,← r.fee_eq,stamp];exact last.le

end R5ZStableInflate
