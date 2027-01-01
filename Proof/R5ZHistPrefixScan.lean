import R5ZHistPrefixLow
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}
variable {t : Patch}

theorem scanShift (er : Early w s) (l : w ≤ x) (sc : Scanned x s P) (d : ℕ) :
    Scanned (x+d) s (P.map (move w d)) := by
  intro B a T e
  obtain ⟨U,c,R,r,rfl,rfl,rfl⟩ := split_map e
  have u := moved_inner d (show w ≤ x+1+U.length by omega) c
  unfold PhysBT.row at u
  rw [TestHigh,List.length_map,show x+d+1+U.length=x+1+U.length+d by omega,u]
  have eq : x+d = shiftVal w d x := by rw [shiftVal,if_pos l]
  rcases sc _ _ _ r with ⟨p,f,t⟩|y
  · exact .inl ⟨_,by rw [moved_parent,f];rfl,eq.trans_lt ((ker_shiftVal_strictMono w d) t)⟩
  right
  rw [charge_over] at y ⊢
  obtain ⟨i,b,h⟩ := y
  refine ⟨i,fun j k => by rw [moved_parent,b j k,eq];rfl,?_⟩
  rw [moved_due]
  have z := (fees_lt w d _ _).mpr h
  rwa [show fees w d s = s from early_fixed d le_rfl er] at z

theorem splitGate (sc : Scanned x s P) (low : Below x s (x+1+P.length) a) :
    P = top x s (P ++ a::R) ∧ bottom x s (P ++ a::R) = a::R := by
  let T := P ++ a::R
  have e : P = top x s T := by
    rcases List.prefix_or_prefix_of_prefix (List.prefix_append P (a::R))
      (show top x s T <+: T from (read_high _ _ _ _).1) with ⟨U,f⟩|⟨U,f⟩
    · cases U with
      | nil => simpa using f
      | cons c U =>
        obtain ⟨W,t⟩ := show top x s T <+: T from (read_high _ _ _ _).1
        have y := scanned x s T P c U f.symm
        rw [← f,List.append_assoc,List.cons_append] at t
        obtain rfl := (List.cons.inj (List.append_cancel_left t)).1
        exact (lt_irrefl _ (separate (History.high_iff.mpr ⟨low.1,y⟩) low)).elim
    cases U with
    | nil => simpa using f.symm
    | cons c U =>
      have y := sc _ _ _ f.symm
      exact ((read_high x (x+1) s T).2.2 c (U ++ a::R) (by
        change T = top x s T ++ _
        calc
          T = (top x s T ++ c::U) ++ a::R := congrArg (· ++ a::R) f.symm
          _ = _ := by rw [List.append_assoc,List.cons_append]) y).elim
  exact ⟨e,by rw [bottom,← show P = top x s (P ++ a::R) from e,List.drop_left]⟩

theorem higherRest (er : Early x Q) (n : Noninc Q) (ns : Noninc s) (lt : Q < s) (b : Column) :
    let a := headColumn x (x+1) b Q
    port (priceRow (x+1) a) s = port (priceRow x b) s ∧
    rest (priceRow (x+1) a) s = rest (priceRow x b) s := by
  have t : amount (bill x Q) = Q := by rw [amount,keys_bill,nu_of_noninc n]
  have r := rest_rebase (priceRow x b) (bill x Q) n t.le
  rw [t] at r
  dsimp only
  rw [head_relative (by omega) b er]
  exact ⟨port_match _ _ n ns lt r,rest_match _ _ n ns lt.le r⟩
end R5Z.HistPrefix
