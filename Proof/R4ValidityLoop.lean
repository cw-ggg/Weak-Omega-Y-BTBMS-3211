import R4ValidityShift

/-! The two ordinary cases use different continuation depths. `Raw.loop` counts
up while nesting the continuations, whereas the locked loop counts down. -/
set_option autoImplicit false
namespace R4Validity
open BTBMS BTBMS.Scan TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw

def focus (s : StopData) (k : Nat) (flag : Bool) : Focus :=
  ⟨s.r+1, s.t+1, col s.Q, s.depth-k, flag⟩

def after (f : Forest) (rd : RootData) : Forest := .node (f.cols.drop (rd.idx+1))

private theorem low_eq (q : Col) (r d : Nat) :
    (col q).entries.map (raised (r+1) d) = (Tree.mapCol (shiftVal r d) q).map cell := by
  rw [entries, treeMapCol_eq_map, List.map_map, List.map_map]
  refine List.map_congr_left fun ⟨p,h⟩ _ => ?_
  simp only [Function.comp, raised, cell, bump_eq, raise_enc, shift]

private theorem high_eq (u : Col) (r d : Nat) :
    (u.map cell).map (fun x => (x.1, raise (r+1) d x.2)) =
      (u.map (fun x => (x.1, shift r d x.2))).map cell := by
  simp only [List.map_map, Function.comp_def, cell, raise_enc]

private theorem insert_eq (u : Col) (r d k : Nat) (z : Forest) :
    insertHigh (r+1) d k (enc z).columns (u.map cell) =
      ((u.dropLast.map (fun x => (x.1, shift r d x.2))) ++
      (u.getLast?.map fun x => (x.1, replaceAt r d z (k-1) x.2)).toList).map cell := by
  cases u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u x =>
    obtain ⟨p,h⟩ := x
    unfold insertHigh
    rw [show TBMS.Native.Column.ofEntries ((u ++ [(p,h)]).map cell) = _ from col_snoc u p h]
    simp only [entries, high_eq, replace_enc, List.dropLast_concat, List.getLast?_concat,
      Option.map_some, Option.toList_some, List.map_append, List.map_cons, List.map_nil, cell]

private theorem prepend_eq (s : StopData) (rd : RootData) (f : Forest) (u : Col)
    (ho : rd.owner = true ↔ (after f rd).cols = []) (j : Nat) (z : Forest) :
    prepend (focus s rd.layer false) (enc (after f rd)) (u.map cell) j (enc z).columns =
      (enc (ordStep s rd f u (j+1) z)).columns := by
  have h : enc (after f rd) = .nil ↔ rd.owner = true := (enc_nil _).trans ho.symm
  simp only [prepend, focus, Nat.add_sub_add_right, low_eq, h, ordStep,
    Nat.add_sub_cancel, Hole.fill]
  split
  · rw [insert_eq, columns]
    simp only [Tree.cols, List.map_cons, List.map_nil, col, List.map_append, List.append_assoc]
  · rw [high_eq, replace_enc, columns, columns]
    simp only [Tree.cols, List.map_cons, col, List.map_append, after]

private theorem loop_first (step : Nat → Forest → Forest) (m : Nat) (z : Forest) :
    ordLoop step (m+1) z = step 1 (ordLoop (fun i => step (i+1)) m z) := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih => rw [ordLoop, ih]; rfl

theorem loop_eq (s : StopData) (rd : RootData) (f : Forest) (u : Col)
    (ho : rd.owner = true ↔ (after f rd).cols = []) (j n : Nat) :
    loop (focus s rd.layer false) (enc (after f rd)) (u.map cell) j n =
      (enc (ordLoop (fun i => ordStep s rd f u (j+i)) n Tree.empty)).columns := by
  induction n generalizing j with
  | zero => rw [loop, ordLoop, enc_empty]; rfl
  | succ n ih =>
    rw [loop, ih, prepend_eq s rd f u ho, loop_first]
    simp only [Nat.add_assoc, Nat.add_comm 1]

#print axioms loop_eq
end R4Validity
