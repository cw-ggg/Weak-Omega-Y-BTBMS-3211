import R5ZSelfWriteYCert
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace R5ZSelfWriteY
open R5Z R5Z.Fee R5Z.Failure R5ZStableScanY
open R5ZStableLineY (Key unit strict)
open R5ZFullWriteY
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open OmegaY.Normalization.Scale.Machine hiding decode
open R5Z.LetterRun R5Z.StrongRun
open R5Z.CrownThin (cell parent input scan stopAt low reverseGrid reverseRow)

theorem native : ∃ s : Expr, s.val = 1 :: 2 :: w ∧ rows (quickInput s) = table ∧ Local (code s) 2 := by
  simpa only [decoded] using permitted actual.1 actual.2

theorem native_strong : ∃ s : Expr, s.val = sourceWord ∧ rows (quickInput s) = strongGrid ∧
    Letter.Strong s ∧ Letter.Relative s := by
  obtain ⟨s,e,r,t⟩ := permitted strong_valid.1 strong_valid.2
  rw [digits_strong] at e
  refine ⟨s,e,r,⟨⟨⟨[5,15,24,51],e⟩,by rw [e];decide⟩,by unfold len;rw [e];decide,?_⟩,t⟩
  intro i hi b
  have v : ∀ i ∈ List.range 6, 2 ≤ i → 4 ≤ sourceWord[i]?.getD 0 := by decide
  have l : i < 6 := by unfold len at b;rw [e] at b;exact b
  have z := v i (List.mem_range.mpr l) hi
  rw [←e,List.getElem?_eq_getElem b] at z;exact z

theorem capped : capY sourceWord = w := by
  obtain ⟨s,h,_,_,r⟩ := represent pred_valid
  rw [digits_pred] at h
  have v : rows (source sourceWord) = predGrid := by
    rw [StrongRun.source,show changeLast Nat.pred sourceWord = s.val from h.symm];exact r
  rw [capY,v,digits_eq];decide +kernel

theorem encoded : strong y = sourceWord ∧ LetterRun.entry y = [w] := by
  refine ⟨rfl,?_⟩
  change [capY sourceWord] = [w]
  rw [capped]

theorem same_cells {s : Expr} {g : Grid} (h : rows (quickInput s) = g) {i : ℕ} (a : i < len s) :
    cell (input s.val) i = cell (restore g) i := by
  subst g
  funext j
  exact (strength_of_slot ((restore_records (quickInput_ok s)).shows (a.trans_eq (code_n _).symm))
    (CrownThin.cell_slot a j)).symm

theorem same_scan {s : Expr} {g : Grid} (h : rows (quickInput s) = g) (j k : ℕ) (b : j+k ≤ len s) :
    CrownThin.scan s.val (input s.val) j k = CrownThin.scan s.val (restore g) j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have l := same_cells h (i:=j) (by omega)
    have p : stopAt s.val (input s.val) j = stopAt s.val (restore g) j := by
      unfold stopAt CrownThin.low parent
      rw [l]
    rw [CrownThin.scan_succ,CrownThin.scan_succ,p,ih _ (by omega)]

theorem same_grid {s : Expr} {g : Grid} (h : rows (quickInput s) = g) (n : ℕ) (b : n ≤ len s) :
    reverseGrid (input s.val) n = reverseGrid (restore g) n := by
  apply List.map_congr_left
  intro i m
  have := List.mem_range.mp m
  have l := same_cells h (i:=i+1) (by omega)
  unfold reverseRow row
  exact congrArg (fun f => (((List.range (i+1)).map f).tail.map Letter.unshift)) l

theorem crown : CrownThin.crown sourceWord = y := by
  obtain ⟨s,e,h,_⟩ := native_strong
  have l : len s = 6 := by unfold len;rw [e];rfl
  have a := same_scan h 2 4 (by omega)
  have b := same_grid h 4 (by omega)
  have c := same_cells h (i:=4) (by omega)
  rw [e] at a b c
  have t : CrownThin.scan sourceWord (input sourceWord) 2 4 = 4 := by rw [a];decide +kernel
  have p : parent (input sourceWord) 4 = 3 := by rw [parent,c];decide +kernel
  have u : CrownThin.unpack (input sourceWord) 4 = [1,3,10] := by
    rw [CrownThin.unpack,b,digits_eq];decide +kernel
  change CrownThin.finish sourceWord (input sourceWord)
    (CrownThin.scan sourceWord (input sourceWord) 2 4)
    (CrownThin.unpack (input sourceWord) (CrownThin.scan sourceWord (input sourceWord) 2 4)) ++ [] = y
  rw [t,u,CrownThin.finish,p];rfl

theorem original : ∃ s : Expr, s.val = y ∧ Letter.Epsilon s ∧ Letter.Entry s [w] := by
  obtain ⟨t,e,_,a,b⟩ := native_strong
  have k := CrownThin.crownMap (.inr a.toThin) b
  rw [e,crown] at k
  exact ⟨_,k.symm,a.image,(LetterRun.graph a.image).mp (by rw [←k];exact encoded.2)⟩

theorem restored : YRestore.joinLetters [w] = sourceWord ∧ YRestore.restoreY [w] = y ∧
    YRestore.read? [w] = some y := by
  obtain ⟨s,e,a,b⟩ := original
  rw [YRestore.join_entry a b,YRestore.restore_entry a b,e]
  exact ⟨encoded.1,rfl,YRestore.read_iff.mpr original⟩
end R5ZSelfWriteY
