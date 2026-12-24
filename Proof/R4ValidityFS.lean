import R4ValidityOrdinary

/-! Special steps, deletion, and the comparison on the archive's admissible class. -/
set_option autoImplicit false
namespace R4Validity
open BTBMS BTBMS.Scan BTBMS.Closure TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
variable {e : Forest} {s : StopData}

private theorem drop_enc (f : Forest) :
    Raw.dropLast (enc f) = enc (.node f.cols.dropLast) := by
  obtain ⟨cs⟩ := f
  cases cs using List.reverseRecOn with
  | nil => rw [enc_node, enc_node]; rfl
  | append_singleton cs c => rw [enc_snoc, Raw.dropLast, Tree.cols, List.dropLast_concat]

private theorem refine_enc (c : Col) (v n : Nat) (h : Forest) :
    TBMS.Floor.refine (col c) (v+1)
      (List.replicate (if col c = .nil then n+1 else n) (enc h)) =
    col ((if c.isEmpty then [(v,h)] else c) ++ List.replicate n (v,h)) := by
  apply column_eq
  rw [TBMS.Floor.refine_entries, entries, entries]
  cases c <;> simp [col_nil, List.replicate_succ, cell]

private theorem run_special {k : Nat} (hs : stopData e = some s) (hy : specialStop s = true)
    (hk : k < s.depth) (n : Nat) :
    run (leftCount e k) (enc (skipLayers e k)) n =
      some (enc (expandSpecial n (s.depth-k) (skipLayers e k))) := by
  obtain ⟨cs,c,p,hcs,hl⟩ := frame hs hk
  have hi := locate_eq (k := k+1) hs hk
  rw [hcs, enc_snoc, col_snoc, run, columns, Tree.cols, List.length_map]
  simp only [← hl, hi, hy, focus, true_and, true_or, if_true]
  by_cases h : s.depth = k+1
  · rw [if_pos (by omega), show s.depth-k = 1 by omega, expandSpecial]
    simp only [List.getLast?_concat, Option.getD_some, List.dropLast_concat, enc_snoc,
      drop_enc, refine_enc]
    omega
  · have ih := run_special (k := k+1) hs hy (by omega) n
    rw [if_neg (by omega), ih, show s.depth-k = s.depth-(k+2)+2 by omega, expandSpecial]
    simp only [List.getLast?_concat, Option.getD_some, List.dropLast_concat, enc_snoc,
      col_snoc, Option.map_some, show s.depth-(k+2)+1 = s.depth-(k+1) by omega]
termination_by s.depth-k

private theorem special (hk : stepKind e = some .special) (n : Nat) :
    Raw.fs (enc e) n = (paperOp e n).map enc := by
  obtain ⟨s,hs,hy⟩ := (stepKind_special_iff e).mp hk
  have hp : 0 < s.depth := by
    simp only [specialStop, Bool.and_eq_true, decide_eq_true_eq] at hy; exact hy.1.1
  have k' : stepKindBody e = some .special := hk
  have s' : stopDataBody e = some s := hs
  simp only [paperOp, paperOpBody, k', s', ← expandSpecial_of_stopData hs hy, Option.map_some]
  exact run_special hs hy hp n

private theorem deletion (hk : stepKind e = some .deletion) (n : Nat) :
    Raw.fs (enc e) n = (paperOp e n).map enc := by
  obtain ⟨cs,h⟩ := List.getLast?_eq_some_iff.mp ((stepKind_deletion_iff e).mp hk)
  rw [paperOp_deletion hk]
  cases e with | node l =>
  change l = _ at h
  subst l
  rw [enc_snoc, Tree.cols, List.dropLast_concat]; rfl

/-- Equality of the indexed operations, including the empty self-loop. -/
theorem fs_eq (he : InL e) (n : Nat) : Raw.fs (enc e) n = (BTBMS.expand e n).map enc := by
  by_cases h : e = Tree.empty
  · rw [h, enc_empty, expand_empty, Option.map_some, enc_empty]; rfl
  have ok := inL_expand_ne_none he n
  rw [expand_eq_paperOp h he.1 he.2.1] at ok ⊢
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp (stepKind_isSome h he.1 he.2.1)
  cases k with
  | deletion => exact deletion hk n
  | special => exact special hk n
  | ordinary => exact ordinary hk n ok

#print axioms fs_eq
end R4Validity
