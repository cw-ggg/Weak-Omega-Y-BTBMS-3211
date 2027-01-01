import R5ZHistoryLayer
/-! 较晚截口落在保留列的同层后体时，严格按该后体的开端重新执行。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {w p q z : ℕ} {A B P R T : Stack} {H V F J K G : Forest} {c l : Column}

theorem Last.project (k : Last w l p J q H c R) (Q : Stack) :
    BT.project w (original w Q l q H c R) = lastBit Q l p J := by
  cases k with
  | found h _ => exact (h Q).project
  | whole f g h t =>
    subst q H c R
    have a := project_shift w (lastBit Q l p J)
    rw [lastBit,Phys.shift_cols,List.map_append,List.map_singleton,move_end] at a
    exact a

theorem Last.initial (k : Last w l p J q H c R) (m : w < z)
    (a : PhysBT.below z (l ++ [(p,K)]) = true) :
    PhysBT.below (z+1) (move w 1 l ++ (q,H)::c) = true := by
  cases l with
  | nil =>
    simp only [List.nil_append,PhysBT.below,decide_eq_true_eq] at a
    change decide (z+1 ≤ q) = true
    rw [decide_eq_true_eq]
    have t : q = shiftVal w 1 p ∨ p = w := by
      cases k with
      | found _ y => exact y.elim (fun h => .inr h.2.1) (fun h => .inl h.1)
      | whole f _ _ _ => exact .inl f
    unfold shiftVal at t; split at t <;> omega
  | cons b l =>
    simp only [List.cons_append,PhysBT.below,decide_eq_true_eq] at a
    simp only [move,mapCol_eq_map,List.map_cons,List.cons_append,PhysBT.below,decide_eq_true_eq]
    rw [shiftVal,if_pos (m.le.trans a)];omega

theorem Last.truncate (k : Last w l p J q H c R) (z : ℕ) :
    Last w l p J q H c (R.takeWhile (PhysBT.below z)) := by
  cases k with
  | whole f g h r => subst R;exact .whole f g h rfl
  | found _ y =>
    rcases y with ⟨rfl,rfl,rfl⟩|⟨rfl,h⟩
    · exact .found (fun _ => .here _ _ _ _ _) (.inl ⟨rfl,rfl,rfl⟩)
    exact .found (fun _ => .inside _ _ _ _ _ h) (.inr ⟨rfl,h⟩)

theorem remove_horizontal {a : Column}
    (h : Horizontal A (B ++ P) a (forest ((B ++ P) ++ c::T))) :
    Horizontal (A ++ B) P a (forest (P ++ c::T)) := by
  generalize y : forest ((B ++ P) ++ c::T) = V at h
  cases h with
  | off m =>
    simp only [forest,Tree.node.injEq,List.append_cancel_left_eq] at y
    rw [y]
    exact .off (by simpa only [List.append_assoc,List.length_append,Nat.add_assoc] using m)
  | on m =>
    have f : forest (P ++ c::T) = complete (A ++ B).length P a := by
      simp only [complete,forest,Tree.node.injEq,List.append_assoc,List.append_cancel_left_eq,
        List.length_append,Nat.add_assoc] at y ⊢
      exact y
    rw [f];exact .on (by simpa only [List.append_assoc,List.length_append,Nat.add_assoc] using m)

theorem remove_pre (h : Finish A (lastBit (B ++ P) l p J) (forest ((B ++ P) ++ c::T))) :
    Finish (A ++ B) (lastBit P l p J) (forest (P ++ c::T)) := by
  rcases h with eq|cl
  · left
    simp only [lastBit,forest,Tree.node.injEq,List.append_assoc,List.append_cancel_left_eq] at eq ⊢
    exact eq
  right
  generalize e : lastBit (B ++ P) l p J = U at cl
  generalize y : forest ((B ++ P) ++ c::T) = V at cl
  cases cl with
  | empty => simp [lastBit,forest,Tree.empty] at e
  | flat off r =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := Protect.bit_same e
    rw [List.length_append,← Nat.add_assoc,← List.length_append] at off
    apply Closes.flat off
    rw [← y] at r
    exact remove_horizontal r
  | deep on g r =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := Protect.bit_same e
    rw [List.length_append,← Nat.add_assoc,← List.length_append] at on
    rw [← List.append_assoc A B] at g
    apply Closes.deep on g
    rw [← y] at r
    exact remove_horizontal r

def Safe (w : ℕ) (A : Stack) (H G : Forest) :=
  ∀ Y, Sealed A Y → H ≤ shift w 1 Y → G ≤ Y

theorem Finish.safe (e : Finish A (project w H) G) : Safe w A H G := by
  intro Y h l
  rcases e with rfl|a
  · exact (project_le _ _ _).mpr l
  exact (a.project_le h).mpr l

theorem body_prefix (z : ℕ) (P T : Stack) :
    PhysBT.body z P ≤ PhysBT.body z (P ++ T) := by
  rw [PhysBT.body,PhysBT.body,List.takeWhile_append]
  split
  · rename_i h
    have t := (List.takeWhile_prefix (l := P) (PhysBT.below z)).eq_of_length h
    rw [t];exact (board_le _ _).mpr (by simp [board,R5Z.OY.pre_le])
  exact le_rfl

theorem body_le_all (z : ℕ) (P : Stack) : PhysBT.body z P ≤ forest P := by
  obtain ⟨Y,k⟩ := List.takeWhile_prefix (l := P) (PhysBT.below z)
  apply (board_le _ _).mpr
  convert R5Z.OY.pre_le (board _) (board Y) using 1
  simp only [board,← List.map_append,k]

/-- 这里只要较早栈的下一号严格大于 w，允许首遇出现在任意槽的内价中。 -/
theorem original_body (m : w < z) (k : Last w l p J q H c R)
    (a : Finish A (lastBit P l p J) (forest (P ++ (l ++ [(p,K)])::T))) :
    Safe w A (PhysBT.body (z+1) (original w P l q H c R).cols)
      (PhysBT.body z (P ++ (l ++ [(p,K)])::T)) := by
  intro Y hy y
  have b := (body_prefix (z+1) (P.map (move w 1)) ((move w 1 l ++ (q,H)::c)::R)).trans y
  rw [body_move 1 m.le] at b
  have d : PhysBT.body z P ≤ Y := le_of_not_gt (fun t => b.not_gt ((shift_lt_shift w 1).mpr t))
  by_cases eq : (P.takeWhile (PhysBT.below z)).length = P.length
  · have e := (List.takeWhile_prefix (l := P) (PhysBT.below z)).eq_of_length eq
    by_cases test : PhysBT.below z (l ++ [(p,K)]) = true
    · have stay : ((P.map (move w 1)).takeWhile (PhysBT.below (z+1))).length = (P.map (move w 1)).length := by
        have u := congrArg Tree.cols (body_move 1 m.le P)
        rw [PhysBT.shift_cols] at u
        simp only [PhysBT.body,Tree.cols,e] at u; rw [u]
      rw [original,forest,Tree.cols,PhysBT.body,List.takeWhile_append,if_pos stay,List.takeWhile_cons,
        if_pos (k.initial m test)] at y
      have v := (project_le w (original w P l q H c (R.takeWhile (PhysBT.below (z+1)))) Y).mpr y
      rw [(k.truncate _).project] at v
      apply (body_le_all _ _).trans
      rcases a with f|cl
      · exact f.trans_le v
      exact (cl.le_iff hy).mpr v
    rw [PhysBT.body,List.takeWhile_append,if_pos eq,List.takeWhile_cons,if_neg test,List.append_nil]
    rw [PhysBT.body,e] at d;exact d
  rw [PhysBT.body,List.takeWhile_append,if_neg eq];exact d

end R5Z.History
