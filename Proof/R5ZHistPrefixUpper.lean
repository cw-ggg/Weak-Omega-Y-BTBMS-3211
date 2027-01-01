import R5ZHistPrefixFloor
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}

/-- 补全不会改动首遇。因此即使上界尚未闭合，只要不使用旧号，也足以约束补全。 -/
theorem hitAgain (hit : Hit w H J) (fin : Finish A J K) : project w K = project w J := by
  rcases fin with rfl|fin
  · rfl
  obtain ⟨L,a,_,t,y,_⟩ := hit.layout 0
  obtain ⟨T,z⟩ := close_prefix fin 0
  change gword J = _ at y
  change gword J ++ T = gword K at z
  apply gword_injective
  rw [project_word,project_word,← z,y,List.append_assoc,List.singleton_append,width_saturated _ a t]

theorem smallMount (h : Sync w 1 g j m v) : ∃ G, mount m.z g.upper = shift w 1 G := by
  obtain ⟨U,y⟩ := h.early g.upper (by simp [Port.s])
  obtain ⟨d,z⟩ := Nat.exists_eq_add_of_le (show w+1 ≤ m.z from h.base.trans_lt h.left.1)
  rw [y,z,Nat.add_assoc,mount_relative]
  refine ⟨shift w d U,?_⟩
  have t := gap_comp 1 (le_refl w) (Nat.le_add_right w d) U
  rw [show w+d-w=d by omega,show w+d+1-w=1+d by omega] at t
  exact t.symm

theorem shiftedHi (h : Sync w d g j m v) : mount v.z j.upper = shift w d (mount m.z g.upper) := by
  apply relKey_injective v.z
  rw [j.real_hi h.right.1,shiftKey h,g.real_hi h.left.1,h.upper]

theorem hitUpper (h : Sync w 1 g j m v) (hit : Hit w H J) (fin : Finish A J K)
    (u : H ≤ mount v.z j.upper) : K ≤ mount m.z g.upper := by
  rw [shiftedHi h] at u
  have a := (project_le _ _ _).mpr u
  rw [hit.project] at a
  obtain ⟨U,t⟩ := smallMount h
  rw [t] at a ⊢
  exact (project_le _ _ _).mp ((hitAgain hit fin).trans_le ((project_le _ _ _).mpr a))
end R5Z.HistPrefix
