import R4SpliceBlocks

/-! Reading the seam and transporting both kinds of first head. -/
set_option autoImplicit false
namespace R4Splice
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open LetterHeight LetterBridge WordPrice
open WeakE.Cover (Reads)

variable {c x d p i : Nat} {s Q t : Row} {a : Letter} {w : List Letter}

theorem physical_ne (x : Nat) (ne : Q ≠ []) : physical x Q ≠ .nil := by
  intro eq
  have e := congrArg Column.entries eq
  simp [Column.entries, ne] at e

theorem readable_of (hg : Good x Q) (r : Reads x (physical x Q) (letters Q)) :
    Readable x Q := by
  obtain ⟨s,eq,_,hs⟩ := decompose r
  have map := congrArg Column.entries eq
  rw [entries_physical, entries_physical] at map
  have sub := prefix_of_entries hg hs.good (by rw [map])
  have len := congrArg List.length map
  rw [List.length_map, List.length_map] at len
  rw [sub.eq_of_length len]
  exact hs

theorem letters_shift (Q : Row) (c d : Nat) :
    letters (Q.map (shift c d)) = (letters Q).map (move c d) := by
  simp only [letters, List.map_map, Function.comp_def, shift]

theorem readable_shift (hc : c < x) (r : Readable x Q) (d : Nat) :
    Readable (x+d) (Q.map (shift c d)) := by
  have e : bump c d x = x+d := if_neg (by omega)
  apply readable_of
  · intro h hh
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hh
    exact e ▸ legal_move (r.good _ ha) c d
  · have h := reads_raise c d hc (r.read Q (List.prefix_refl _))
    rw [raise_physical, e, ← letters_shift] at h
    exact h

private theorem legal_mono (h : Legal c a) (le : c ≤ x) : Legal x a := by
  cases a using WithBot.recBotCoe with
  | bot => trivial
  | coe z =>
    change (ofLex z).2 = ⊤ ∨ (ofLex z).2 < (c : Label) at h
    exact h.imp_right fun l => l.trans_le (WithTop.coe_le_coe.mpr le)

/-- The nonempty shell provides the first parent. No first-parent condition is
needed for the donor suffix itself. -/
theorem readable_append (r : Readable x Q) (ne : Q ≠ [])
    (ok : Good x t) (par : ∀ h ∈ t, h.1 < x) : Readable x (Q ++ t) := by
  induction t using List.reverseRecOn with
  | nil => simpa using r
  | append_singleton t h ih =>
    have prev := ih (fun z hz => ok z (by simp [hz])) (fun z hz => par z (by simp [hz]))
    have hp := par h (by simp)
    have hv := ok h (by simp)
    rw [← List.append_assoc]
    apply readable_of
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact prev.good _ hz
      · exact (List.mem_singleton.mp hz).symm ▸ hv
    · obtain ⟨p,a⟩ := h
      rw [physical_snoc, letters, List.map_append]
      exact .add (prev.read _ (List.prefix_refl _)) hp
        (fun h => (physical_ne x (by simp [ne]) h).elim) hv

theorem seam_readable (hc : c < x) (hs : Readable c s) (hq : Readable x Q)
    (ne : Q ≠ []) (d : Nat) : Readable (x+d) (seam c d s Q) := by
  apply readable_append (readable_shift hc hq d) (by simp [ne])
  · exact fun h hh => legal_mono (hs.good h (List.mem_of_mem_drop hh)) (by omega)
  · exact fun h hh => (hs.parent h (List.mem_of_mem_drop hh)).trans_le (by omega)

/-- A local low first head survives in every copy of the shell. This moves
finite label zero as well when `c = 0`. -/
theorem shell_qualifies (h : Qualifies Q p w) (s : Row) (c d : Nat) :
    Qualifies (seam c d s Q) (bump c d p) (w.map (move c d)) := by
  obtain ⟨t,a,pre,le⟩ := h
  have sub := (pre.map (shift c d)).trans (List.prefix_append _ (survivors s Q))
  rw [List.map_append, List.map_singleton] at sub
  refine ⟨t.map (shift c d),move c d a,sub,?_⟩
  have m := map_mono c d le
  rw [← move_price, List.map_append, List.map_singleton, ← letters_shift] at m
  exact m

theorem qualifies_index : Qualifies s p w ↔ ∃ i, ∃ hi : i < s.length,
    s[i].1 = p ∧ w ≤ ν ((letters s).take (i+1)) := by
  constructor
  · rintro ⟨t,a,⟨z,rfl⟩,le⟩
    refine ⟨t.length,by simp,?_,?_⟩
    · rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]
      simp
    · rw [letters, ← List.map_take, show t.length + 1 = (t ++ [(p,a)]).length by simp,
        List.take_left, List.map_append, List.map_singleton]
      exact le
  · rintro ⟨i,hi,rfl,hw⟩
    refine ⟨s.take i,s[i].2,?_,?_⟩
    · simpa only [List.take_succ_eq_append_getElem hi, Prod.mk.eta] using List.take_prefix (i+1) s
    · simp only [letters, ← List.map_take, List.take_succ_eq_append_getElem hi,
        List.map_append, List.map_singleton] at hw
      exact hw

theorem survivor_qualifies (hs : Good c s) (Q : Row) (d : Nat)
    (hi : i < s.length) (hc : cursor (letters s) (letters Q) ≤ i)
    (le : w ≤ ν ((letters s).take (i+1))) : Qualifies (seam c d s Q) s[i].1 w := by
  let k := cursor (letters s) (letters Q)
  have hk : k ≤ i := hc
  have mem : (seam c d s Q)[Q.length + (i-k)]? = some s[i] := by
    rw [seam, List.getElem?_append_right (by simp), List.length_map,
      Nat.add_sub_cancel_left, survivors, List.getElem?_drop, show cursor (letters s) (letters Q) +
        (i-k) = i by change k + (i-k) = i; omega, List.getElem?_eq_getElem hi]
  obtain ⟨hidx,e⟩ := List.getElem?_eq_some_iff.mp mem
  exact qualifies_index.mpr ⟨_,hidx,congrArg Prod.fst e,le.trans_eq (seam_boundary hs Q d i hc hi).symm⟩

/-- A skipped donor head is paid for by the last shifted shell head, and
otherwise the donor head retains its old inclusive boundary. The threshold is
arbitrary. No boundedness or representability hypothesis is needed here. -/
theorem donor_or_shell (hs : Good c s) (ends : ∃ P a, Q = P ++ [(c,a)])
    (h : Qualifies s p w) (d : Nat) :
    Qualifies (seam c d s Q) p w ∨ Qualifies (seam c d s Q) (bump c d c) w := by
  obtain ⟨i,hi,rfl,le⟩ := qualifies_index.mp h
  rcases le_or_gt (cursor (letters s) (letters Q)) i with hc | hc
  · exact .inl (survivor_qualifies hs Q d hi hc le)
  right
  rw [← cursor_shell hs Q d] at hc
  have paid := le.trans ((raw_skip_donor_iff _ _ i (by simpa [letters] using hi)).mp hc)
  obtain ⟨P,a,rfl⟩ := ends
  refine ⟨P.map (shift c d),move c d a,?_,?_⟩
  · rw [seam, List.map_append, List.map_singleton]
    exact List.prefix_append _ _
  · rw [List.map_append, List.map_singleton, letters, List.map_append, List.map_singleton] at paid
    exact paid

#print axioms physical_ne
#print axioms readable_of
#print axioms letters_shift
#print axioms readable_shift
#print axioms readable_append
#print axioms seam_readable
#print axioms shell_qualifies
#print axioms qualifies_index
#print axioms survivor_qualifies
#print axioms donor_or_shell
end R4Splice
