import R5ZHistPendingBack
set_option autoImplicit false
namespace R5Z.HistPending
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

theorem LocalTest.shorter (h : LocalTest A x s P c T) (sub : R <+: T) : LocalTest A x s P c R := by
  intro sc bill f closed Y cl m hi
  have l : forest R ≤ forest T := forest_prefix sub
  obtain ⟨fixed,u⟩ := h sc bill f closed Y cl m (hi.trans_le l)
  exact ⟨fixed,fun j pos same => (beta_mono j l).trans (u _ pos same)⟩

theorem Law.part (h : Law A D s) (sub : U ++ V.cols <+: D.cols) : Law (A ++ U) V s := by
  intro B x P c R pos e
  obtain ⟨T,t⟩ := sub
  rw [e,List.append_assoc,List.append_assoc,List.append_assoc,List.cons_append] at t
  rw [List.append_assoc] at pos ⊢
  apply LocalTest.shorter (T := R ++ T) _ (List.prefix_append _ _)
  exact h (U ++ B) x P c _ pos (by rw [List.append_assoc];exact t.symm)

theorem Law.unshift (gap : Gap w d A B) (lt : w < A.length) (er : Early w s)
    (old : Law B (shift w d V) s) : Law A V s := by
  intro U x P c R pos e
  have len : (B ++ U.map (move w d)).length = x+d+1 := by
    rw [List.length_append] at pos
    rw [List.length_append,List.length_map,gap.len];omega
  apply LocalTest.unshift (gap.append U) (by rw [List.length_append] at pos;omega) er
  apply old _ _ _ _ _ len
  rw [PhysBT.shift_cols,e,List.map_append,List.map_append,List.map_cons]

theorem Law.read (h : Host A b) (sel : Selection A b Q P V D)
    (early : Early A.length Q) (er : Early A.length s) (old : Law (A ++ [b]) D s) :
    Law (receive A b Q) V s := by
  have y := (gap_insert h.sound (by simp) P).append [headColumn A.length (A.length+1) b Q]
  rw [List.length_append,List.length_singleton,List.map_singleton,crown_shift h.ear early,
    List.append_assoc (A ++ [b]) P] at y
  apply Law.unshift y (by simp) (earlyNext er)
  exact old.part sel.tree

end R5Z.HistPending
