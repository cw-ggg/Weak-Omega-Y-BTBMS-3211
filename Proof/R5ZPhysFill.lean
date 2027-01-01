import R5ZPhysRename

/-! 末件纯价变为最低时按新宿主改号。实际全链在任意插号下逐列对应。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {w d z x p i : ℕ} {c a : Column} {R : Row Key} {Q : List Key}

theorem moved_last (w d x : ℕ) (a : ℕ × Key) :
    floorLast (shiftVal w d x) (stepSlot w d a) = stepSlot w d (floorLast x a) := by
  simp only [floorLast,stepSlot,moved_positive]
  split <;> simp [moved_degree,moved_floor]

theorem moved_short (w d x : ℕ) (R : Row Key) :
    shortRest (shiftVal w d x) (moved w d R) = moved w d (shortRest x R) := by
  apply List.ext_getElem
  · simp [short_length,moved]
  intro i l r
  simp only [shortRest,moved,List.length_map,List.getElem_modify,List.getElem_map]
  split <;> simp [moved_last]

theorem moved_bill (w d x : ℕ) (Q : List Key) :
    bill (shiftVal w d x) (fees w d Q) = moved w d (bill x Q) := by
  simp [bill,fees,moved,stepSlot,Function.comp_def]

theorem moved_min (d : ℕ) (h : w ≤ x) {z i j : ℕ} {r : Column}
    (addr : z = x+d) (m : mark (priceRow x c) = some i) (n : mark (priceRow z r) = some j)
    (key : due (priceRow z r) j = fees w d (due (priceRow x c) i))
    (tail : rest (priceRow z r) (due (priceRow z r) j) =
      moved w d (rest (priceRow x c) (due (priceRow x c) i))) :
    minColumn z r j = move w d (minColumn x c i) := by
  subst z
  rw [← price_eq (x+d+1),min_relative _ _ n]
  have e := moved_inner d (h.trans (Nat.le_succ _)) (minColumn x c i)
  rw [show x.succ+d = x+d+1 by omega] at e
  unfold PhysBT.row at e
  rw [e,min_relative _ _ m,minRow,minRow,tail,key,← show shiftVal w d x = x+d by rw [shiftVal,if_pos h],
    moved_short,moved_bill,moved,List.map_append]

theorem moved_next_at (d : ℕ) (h : w ≤ x) {z i j : ℕ} {r : Column}
    (addr : z = x+d) (m : mark (priceRow x c) = some i) (n : mark (priceRow z r) = some j)
    (key : due (priceRow z r) j = fees w d (due (priceRow x c) i))
    (tail : rest (priceRow z r) (due (priceRow z r) j) =
      moved w d (rest (priceRow x c) (due (priceRow x c) i))) :
    nextMin z r = (nextMin x c).map (move w d) := by
  simp only [nextMin,m,n,tail,moved_min d h addr m n key tail,moved,List.isEmpty_map]
  split <;> rfl

theorem moved_next (d : ℕ) (h : w ≤ x) (c : Column) :
    nextMin (x+d) (move w d c) = (nextMin x c).map (move w d) := by
  have v := moved_inner d h c
  unfold PhysBT.row at v
  have n := (congrArg mark v).trans (moved_mark w d _)
  cases m : mark (priceRow x c) with
  | none => simp only [nextMin,n,m];rfl
  | some i =>
    exact moved_next_at d h rfl m (n.trans m) (by rw [v,moved_due]) (by rw [v,moved_due,moved_rest])

theorem moved_debt (w d : ℕ) (R : Row Key) : debt (moved w d R) = debt R := by
  simp only [debt,moved_mark,moved_due,moved_rest]
  cases mark R <;> simp [moved]

theorem moved_fill (d : ℕ) (h : w ≤ x) (c : Column) (n : ℕ) :
    fill n (x+d) (move w d c) = (fill n x c).map (move w d) := by
  induction n generalizing x c with
  | zero => rfl
  | succ n ih =>
    rw [fill_succ,moved_next d h,fill_succ]
    cases nextMin x c with
    | none => rfl
    | some a =>
      simp only [Option.map_some,List.map_cons,show x+d+1 = x+1+d by omega,ih (h.trans (Nat.le_succ _))]

theorem moved_close (d : ℕ) (h : w ≤ x) (c : Column) :
    closeLevel (x+d) (move w d c) = (closeLevel x c).map (move w d) := by
  have v := moved_inner d h c
  unfold PhysBT.row at v
  rw [closeLevel,v,moved_debt,moved_fill d h];rfl

theorem close_from_next (d : ℕ) (h : w ≤ x) {z : ℕ} {r : Column} (addr : z = x+d)
    (next : nextMin z r = (nextMin x c).map (move w d)) :
    closeLevel z r = (closeLevel x c).map (move w d) := by
  subst z
  rw [close_eq,next,close_eq x]
  cases nextMin x c with
  | none => rfl
  | some a =>
    simp only [Option.map_some,List.map_cons,show x+d+1 = x+1+d by omega,moved_close d (h.trans (Nat.le_succ _))]

theorem shift_cols (x d : ℕ) (S : Stack) : shift x d (forest S) = forest (S.map (move x d)) := by
  induction S with
  | nil => rfl
  | cons c S ih =>
    simp only [shift,forest,Tree.map,Tree.mapCols,List.map_cons] at ih ⊢
    rw [Tree.node.inj ih]

end R5Z.Phys
