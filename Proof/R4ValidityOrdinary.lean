import R4ValidityRoute

/-! The ordinary splice at the actual visible root. -/
set_option autoImplicit false
namespace R4Validity
open BTBMS BTBMS.Scan BTBMS.Closure TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
variable {e : Forest} {s : StopData} {rd : RootData}

private theorem donor (hs : stopData e = some s) (hr : rootData e = some rd) :
    let f := skipLayers e rd.layer
    retain (s.r+1) (s.t-s.r) (((enc f).columns[rd.idx]?.getD .nil).entries)
        (col s.Q).entries = (((e.colAt rd.col).getD []).drop rd.cursor).map cell := by
  obtain ⟨_,_,_,hi,_,hc⟩ := root_facts_D3 hs hr
  obtain ⟨_,_,_,_,hrt,_⟩ := rootData_spec hs hr
  have hscan := rootAppendingStart_of_rootData hs hr
  rw [rootAppendingStart, List.dropLast_concat] at hscan
  rw [hc, List.getElem?_eq_getElem hi, Option.getD_some] at hscan
  simp only [columns, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some, entries, retain_eq hrt.le, keys, hscan, hc]

private theorem splice_here (hs : stopData e = some s) (hr : rootData e = some rd)
    (n : Nat) (ok : paperOp e n ≠ none) :
    splice (leftCount e rd.layer) (enc (skipLayers e rd.layer)) (focus s rd.layer false) n =
      some (enc (replaceAt 0 0 (ordZ e s rd n) (s.depth-rd.layer) (skipLayers e rd.layer))) := by
  obtain ⟨_,hf,he,hi,ho,_⟩ := root_facts_D3 hs hr
  obtain ⟨_,_,_,_,hrt,_⟩ := rootData_spec hs hr
  have own : rd.owner = true ↔ (after (skipLayers e rd.layer) rd).cols = [] := by
    rw [ho, after, Tree.cols, List.drop_eq_nil_iff]; omega
  have gur : ¬(0 < n ∧ enc (after (skipLayers e rd.layer) rd) = .nil ∧
      (((e.colAt rd.col).getD []).drop rd.cursor).map cell = []) := by
    rintro ⟨hn,ha,hd⟩
    apply ok
    rw [paperOp_ordinary (rootData_unpack hs hr).1 hs hr]
    simp [own.mpr ((enc_nil _).mp ha), List.map_eq_nil_iff.mp hd, hn.ne']
  have rest : Expr.ofColumns ((enc (skipLayers e rd.layer)).columns.drop (rd.idx+1)) =
      enc (after (skipLayers e rd.layer) rd) := by
    rw [columns, after, enc_node, List.map_drop]
  have hlen := columns (skipLayers e rd.layer)
  have hl := congrArg List.length hlen
  rw [List.length_map] at hl
  simp only [splice, focus, Nat.add_sub_add_right]
  rw [if_neg (by omega)]
  simp only [Nat.add_sub_cancel,
    show s.r+1-leftCount e rd.layer = rd.idx+1 by omega, donor hs hr, rest]
  erw [if_neg gur, loop_eq s rd _ _ own]
  simp only [Nat.zero_add, replace_zero, ordZ, hf, Option.getD_some]

private theorem climb {k : Nat} (hs : stopData e = some s) (hr : rootData e = some rd)
    (hn : specialStop s = false) (hk : k ≤ rd.layer) (n : Nat) (ok : paperOp e n ≠ none) :
    run (leftCount e k) (enc (skipLayers e k)) n =
      some (enc (replaceAt 0 0 (ordZ e s rd n) (s.depth-k) (skipLayers e k))) := by
  obtain ⟨hj,_,he,hi,_⟩ := root_facts_D3 hs hr
  rcases hk.eq_or_lt with h|h
  · subst k
    rw [run_here hs hn hj (by rw [leftCount_succ_D3]; omega)]
    exact splice_here hs hr n ok
  · have := leftCount_mono_D3 e (j := k+1) h
    exact run_above hs hn (by omega) (by omega) n _ (climb hs hr hn h n ok)
termination_by rd.layer-k

theorem ordinary (hk : stepKind e = some .ordinary) (n : Nat) (ok : paperOp e n ≠ none) :
    Raw.fs (enc e) n = (paperOp e n).map enc := by
  obtain ⟨s,_,hs,hn,_⟩ := (stepKind_ordinary_iff e).mp hk
  obtain ⟨rd,hr⟩ := Option.isSome_iff_exists.mp (rootData_of_ordinary hk)
  have h := climb hs hr hn (Nat.zero_le _) n ok
  rw [paperOp_ordinary hk hs hr] at ok ⊢
  split
  · rename_i hg; exact (ok (if_pos hg)).elim
  · exact h

#print axioms ordinary
end R4Validity
