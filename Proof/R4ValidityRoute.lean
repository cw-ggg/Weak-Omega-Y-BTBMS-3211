import R4ValidityLoop

/-! Read the rightmost route at its actual global offsets. -/
set_option autoImplicit false
namespace R4Validity
open BTBMS BTBMS.Scan BTBMS.Closure TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
variable {e : Forest} {s : StopData} {rd : RootData} {k : Nat}

/-- Unpack one strict container of the active route. -/
theorem frame (hs : stopData e = some s) (hk : k < s.depth) :
    ∃ cs c p, skipLayers e k = .node (cs ++ [c ++ [(p,skipLayers e (k+1))]]) ∧
      leftCount e (k+1) = leftCount e k + cs.length + 1 := by
  obtain ⟨_,_,_,_,h,_⟩ := stopData_core hs
  obtain ⟨c,p,hc,hp,_⟩ := h k hk
  obtain ⟨cs,hcs⟩ := List.getLast?_eq_some_iff.mp hc
  obtain ⟨a,ha⟩ := List.getLast?_eq_some_iff.mp hp
  refine ⟨cs,a,p,?_,?_⟩
  · rw [← ha, ← hcs]; cases skipLayers e k; rfl
  · rw [leftCount_succ_D3, hcs, List.length_append]; simp [Nat.add_assoc]

theorem at_stop (hs : stopData e = some s) :
    ∃ cs, skipLayers e s.depth = .node (cs ++ [s.Q ++ [(s.r,Tree.empty)]]) ∧
      s.t = leftCount e s.depth + cs.length ∧ s.col.col = cs.length := by
  obtain ⟨hcc,_,_,hlast,_⟩ := stopData_core hs
  obtain ⟨cs,hcs⟩ := List.getLast?_eq_some_iff.mp hlast
  refine ⟨cs,?_,?_,?_⟩
  · rw [← hcs]; cases skipLayers e s.depth; rfl
  · rw [← tailNum_of_stopData hs, tailNum, hcs]; simp
  · rw [hcs] at hcc; simpa using hcc

theorem positive_offset (hs : stopData e = some s) :
    0 < leftCount e s.depth ↔ 0 < s.depth := by
  by_cases h : s.depth = 0
  · simp [h,leftCount]
  · obtain ⟨_,_,_,_,hl⟩ := frame (k := 0) hs (by omega)
    have := leftCount_mono_D3 e (j := 0 + 1) (k := s.depth) (by omega)
    omega

theorem locate_eq {k : Nat} (hs : stopData e = some s) (hk : k ≤ s.depth) :
    locate (leftCount e k) (enc (skipLayers e k)) = some (focus s k (specialStop s)) := by
  by_cases h : k = s.depth
  · subst k
    obtain ⟨cs,hcs,ht,hc⟩ := at_stop hs
    have hsp : decide (leftCount e s.depth > 0 ∧ col s.Q = .nil ∧
        True ∧ s.r+1 = leftCount e s.depth) = specialStop s := by
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, gt_iff_lt, positive_offset hs, col_nil, true_and,
        specialStop, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, hc, ht]
      grind
    rw [hcs, enc_snoc, col_snoc, enc_empty, locate, columns, Tree.cols, List.length_map,
      locate]
    simp only [focus, Nat.sub_self, hsp, ht]
  · obtain ⟨cs,c,p,hcs,hl⟩ := frame (k := k) hs (by omega)
    have ih := locate_eq (k := k+1) hs (by omega)
    rw [hcs, enc_snoc, col_snoc, locate, columns, Tree.cols, List.length_map]
    simp only [← hl, ih, above, focus, show s.depth - (k+1) + 1 = s.depth-k by omega]
termination_by s.depth - k

/-- At a root layer the calling convention and the splice guard both agree. -/
theorem run_here (hs : stopData e = some s) (hn : specialStop s = false)
    (hk : k ≤ s.depth) (hr : s.r < leftCount e (k+1)) (n : Nat) :
    run (leftCount e k) (enc (skipLayers e k)) n =
      splice (leftCount e k) (enc (skipLayers e k)) (focus s k false) n := by
  rcases hk.eq_or_lt with h|h
  · subst k
    obtain ⟨cs,hcs,ht,_⟩ := at_stop hs
    rw [hcs, enc_snoc, col_snoc, enc_empty, run]
    simp only [locate, columns, Tree.cols, List.length_map, focus, ht, Nat.sub_self]
  · obtain ⟨cs,c,p,hcs,hl⟩ := frame hs h
    have hi := locate_eq hs h
    rw [hcs, enc_snoc, col_snoc, run, columns, Tree.cols, List.length_map]
    simp only [← hl, hi, hn, focus, above, Bool.false_eq_true, false_and, false_or,
      if_false, show ¬leftCount e (k+1) < s.r+1 by omega,
      show s.depth-(k+1)+1 = s.depth-k by omega]

/-- A strict container above the root only rewraps the modified child. -/
theorem run_above (hs : stopData e = some s) (hn : specialStop s = false)
    (hk : k < s.depth) (hr : leftCount e (k+1) ≤ s.r) (n : Nat) (z : Forest)
    (ih : run (leftCount e (k+1)) (enc (skipLayers e (k+1))) n =
      some (enc (replaceAt 0 0 z (s.depth-(k+1)) (skipLayers e (k+1))))) :
    run (leftCount e k) (enc (skipLayers e k)) n =
      some (enc (replaceAt 0 0 z (s.depth-k) (skipLayers e k))) := by
  obtain ⟨cs,c,p,hcs,hl⟩ := frame hs hk
  have hi := locate_eq hs hk
  rw [hcs, show s.depth-k = s.depth-(k+1)+1 by omega, spx_replaceAt_succ,
    enc_snoc, col_snoc, run, columns, Tree.cols, List.length_map]
  simp only [← hl, hi, hn, focus, Bool.false_eq_true, false_and, false_or, if_false,
    show leftCount e (k+1) < s.r+1 by omega, if_true, ih, Option.map_some, enc_snoc, col_snoc]

#print axioms locate_eq
#print axioms run_here
#print axioms run_above
end R4Validity
