import R5ZPhysBTKept

/-! 同额时旧比较的右侧无需读低孩子。紧凑字数允许任意嵌套。 -/
set_option autoImplicit false
namespace R5Z.PhysBT
open BTBMS Scan Closure R5Z.BT

private theorem later_short {a : ℕ × Forest} {c : Column} (m : a ∈ c) :
    N_E3 a.2 < (gwordLater 0 c).length := by
  induction c with
  | nil => contradiction
  | cons b c ih =>
    rcases b with ⟨p,F⟩
    rw [gwordLater,List.length_cons,List.length_append,len_gwordAt_E3]
    rcases List.mem_cons.mp m with rfl | m
    · simp
    · have := ih m; omega

private theorem slot_short {a : ℕ × Forest} {c : Column} (m : a ∈ c) :
    N_E3 a.2 < (gwordCol 0 c).length := by
  cases c with
  | nil => contradiction
  | cons b c =>
    rcases b with ⟨p,F⟩
    rw [gwordCol,List.length_cons,List.length_append,len_gwordAt_E3]
    rcases List.mem_cons.mp m with rfl | m
    · simp
    · have := later_short m; omega

private theorem words_cols (F : Forest) : N_E3 F = (gwordCols 0 F.cols).length := by
  cases F; rfl

private theorem col_le {c : Column} {A : Stack} (m : c ∈ A) :
    (gwordCol 0 c).length ≤ (gwordCols 0 A).length := by
  induction A with
  | nil => contradiction
  | cons a A ih =>
    rw [gwordCols,List.length_append]
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · have := ih m; omega

private theorem prefix_le {A B : Stack} (p : A <+: B) :
    (gwordCols 0 A).length ≤ (gwordCols 0 B).length := by
  obtain ⟨C,rfl⟩ := p
  rw [gwordCols_append_E3,List.length_append]; omega

theorem View.short {b j : ℕ} {F H : Forest} {t : Trail} {B : Stack} {c : Column}
    (v : View b F t j B c H) : N_E3 H < N_E3 F := by
  induction v with
  | @here b F j c e =>
    have u := N_col_pos_E3 c
    rw [words_cols,Tree.cols,gwordCols,gwordCols,List.append_nil] at u
    have h := List.take_append_drop (j+1) F.cols
    apply_fun (fun D => (gwordCols 0 D).length) at h
    simp only [List.take_add_one,e,Option.toList_some,gwordCols_append_E3,List.length_append,
      gwordCols,List.append_nil] at h
    have l := prefix_le (B := F.cols.drop (j+1)) (List.takeWhile_prefix (PhysBT.below (b+j)))
    rw [words_cols,body,Tree.cols,words_cols]
    omega
  | down e f _ ih =>
    rw [words_cols] at ih ⊢
    rw [words_cols]
    exact (ih.trans (slot_short (List.mem_of_getElem? f))).trans_le (col_le (List.mem_of_getElem? e))

private theorem cut_right {a b c : List Atom} (h : a ≤ b ++ c) (l : a.length ≤ b.length) : a ≤ b := by
  induction a generalizing b with
  | nil => exact nil_le_list _
  | cons x a ih =>
    cases b with
    | nil => simp at l
    | cons y b =>
      rw [List.cons_append,le_iff_lt_or_eq,List.cons_lt_cons_iff,List.cons.injEq] at h
      rw [le_iff_lt_or_eq,List.cons_lt_cons_iff,List.cons.injEq]
      simp only [List.length_cons,Nat.succ_le_succ_iff] at l
      rcases h with (h | ⟨rfl,h⟩) | ⟨rfl,h⟩
      · exact .inl (.inl h)
      · have := ih h.le l; grind
      · have := ih h.le l; grind

private theorem gword_order (a b : Forest) : gword a ≤ gword b ↔ a ≤ b := by
  rw [← not_lt,← not_lt,gword_lt_iff,Forest.lt_iff_cmp]

theorem trim_low {F H : Forest} (W : Stack) (l : N_E3 H ≤ N_E3 F) (y d : ℕ)
    (old : H ≤ shift y d (.node (F.cols ++ W))) : H ≤ shift y d F := by
  rw [← gword_order,gword_shift] at old ⊢
  cases F with
  | node A =>
    rw [show gword (Tree.node ((Tree.node A).cols ++ W)) = gword (Tree.node A) ++ gwordCols 0 W
        from gwordCols_append_E3 _ _ _,List.map_append] at old
    exact cut_right old (by rw [List.length_map]; exact l)

/-- 两侧同在首遇之前截住，左边后体无需借到供应根的低孩子。 -/
theorem View.project_same {b j : ℕ} {F H : Forest} {t : Trail} {B : Stack} {c : Column}
    (v : View b F t j B c H) (W : Stack) (w d : ℕ)
    (old : H ≤ shift (w+1) d (.node (F.cols ++ W))) :
    project w H ≤ shift w d (project w F) := by
  rw [project_le,shift_add]
  have h := shift_le_shift_D3 (w+1) d ((project_le w F _).mp (le_refl _))
  have gap : shift (w+1) d (shift w 1 (project w F)) = shift w (1+d) (project w F) := by
    simpa only [Nat.add_sub_cancel_left,show w+1+d-w = 1+d by omega] using
      gap_comp d (Nat.le_succ w) (le_refl (w+1)) (project w F)
  rw [gap] at h
  exact (trim_low W v.short.le _ _ old).trans h

end R5Z.PhysBT
