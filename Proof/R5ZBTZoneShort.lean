import R5ZBTZoneSize

/-! 即使尚未知道弱区名字标准，也可证明所有子码严格较短。 -/
set_option maxHeartbeats 1400000
namespace R5ZBTZone
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT
variable {a d v b : Forest} {i : ℕ}

theorem trim_mass (v : Forest) : mu (trim v) ≤ mu v := by
  obtain ⟨t,h⟩ := List.takeWhile_prefix (stays 1) (l:=v.cols.tail)
  have z : (v.cols.take 1 ++ segment 1 v.cols.tail) ++ t = v.cols := by
    rw [List.append_assoc,segment,h,← List.drop_one,List.take_append_drop]
  have e := mu_app (v.cols.take 1 ++ segment 1 v.cols.tail) t
  rw [z,mu_cols] at e
  exact (Nat.le_add_right _ _).trans_eq e.symm

theorem tail_mass (v : Forest) (i : ℕ) : mu (tailAt v i) ≤ mu v := by
  have h := mu_app (v.cols.take i) (v.cols.drop i)
  rw [List.take_append_drop,mu_cols] at h
  exact (Nat.le_add_left _ _).trans_eq h.symm

theorem hat_mass (h : 1 < cut v) : mu (lift (high v)) ≤ mu v + 1 := by
  have e := mu_app (v.cols.take (cut v)) (v.cols.drop (cut v))
  rw [List.take_append_drop,mu_cols] at e
  have l : mu (high v) ≤ mu v := (Nat.le_add_right _ _).trans_eq e.symm
  have k := congrArg mu (unlift (high v))
  rw [mu_map] at k
  have g : 1 < (high v).cols.length := by rw [cut_len];exact h
  cases t : (high v).cols with
  | nil => rw [t] at g;contradiction
  | cons c cs =>
    have p : 0 < mass [c] := mu_pos_E2 (by simp [Tree.cols])
    rw [← mu_cols (high v),t,← mass,cons_mass] at l
    rw [t,List.tail_cons] at k
    have u := mu_cols (lift (high v))
    conv_lhs at u => rw [lift,Tree.cols,← mass,cons_mass,show mass [doubleRoot] = 2 from rfl]
    change 2 + mu (.node (lift (high v)).cols.tail) = _ at u
    unfold mass at *;omega

theorem spell_mass (m : b ∈ letters v ∨ b ∈ scanLetters v) : mu b ≤ mu v + 1 := by
  have z : (1 < cut v ∧ b = lift (high v)) ∨ b ∈ blocks v ∨ b ∈ scanBlocks v := by
    rcases m with m|m
    · rw [letters] at m;split at m
      · next t =>
        rcases prepend_mem m with u|u
        · exact .inl ⟨t,u⟩
        exact .inr (.inl (List.mem_filter.mp u).1)
      exact .inr (.inl (List.mem_filter.mp m).1)
    simp only [scanLetters] at m;split at m
    · next t =>
      rcases prepend_mem m with u|u
      · exact .inl ⟨t,u⟩
      exact .inr (.inr (List.mem_filter.mp u).1)
    exact .inr (.inr (List.mem_filter.mp m).1)
  rcases z with ⟨h,rfl⟩|z|z
  · exact hat_mass h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp z
    apply (trim_mass _).trans
    rw [normalTail,rebase,mu_map];exact (tail_mass _ _).trans (Nat.le_succ _)
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp z
  rw [scanAt,mu_map]
  exact (trim_mass _).trans ((tail_mass _ _).trans (Nat.le_succ _))

theorem shorter (h : isDouble d = true) (m : a ∈ atoms d)
    (k : b ∈ letters a ∨ b ∈ scanLetters a) : mu b < mu d :=
  (spell_mass k).trans_lt (atoms_mass h m)

theorem absent (h : isDouble d = true) (m : a ∈ atoms d) : d ∉ letters a ∧ d ∉ scanLetters a :=
  ⟨fun t => (lt_irrefl _ (shorter h m (.inl t))),fun t => (lt_irrefl _ (shorter h m (.inr t)))⟩

end R5ZBTZone
