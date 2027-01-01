import R5ZHistLocalProject
/-! 对本根和每一个水平公用根，实付受紧后首段与两裸之大者控制。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

def Front (x : ℕ) (V : Forest) := ∀ a, V.cols.head? = some a → Limit x (x+1) V (budget x a)

def Ledger (A R : Stack) := ∀ P c T, R = P ++ c::T → Public (A ++ P ++ [c]) (A ++ P).length →
    Front (A ++ P).length (forest T)

theorem front_prefix (h : Front x V) (f : G.cols <+: V.cols) : Front x G := by
  intro a y
  obtain ⟨R,e⟩ := f
  have d := h a (by rw [← e,List.head?_append_of_ne_nil _ (by intro eq;rw [eq] at y;contradiction)];exact y)
  rw [← unpack V,← e,limit_append,unpack] at d
  exact d.1

theorem front_drop_gap (l : w ≤ x) (h : Front (x+d) (shift w d V)) : Front x V := by
  intro a y
  have b := h (move w d a) (by rw [PhysBT.shift_cols,List.head?_map,y];rfl)
  apply (limit_move (w := w) (d := d) (by omega)).mp
  rw [shiftVal,if_pos l,← budget_shift l,show x+1+d=x+d+1 by omega];exact b

theorem ledger_prefix (h : Ledger A R) (e : P <+: R) : Ledger A P := by
  obtain ⟨W,rfl⟩ := e
  intro U c T u p
  apply front_prefix (h U c (T ++ W) (by rw [u,List.append_assoc,List.cons_append]) p)
  exact List.prefix_append _ _

theorem ledger_cons : Ledger A (c::T) ↔
    (Public (A ++ [c]) A.length → Front A.length (forest T)) ∧ Ledger (A ++ [c]) T := by
  constructor
  · intro h
    refine ⟨by simpa using h [] c T rfl,fun P a R e => ?_⟩
    simpa using h (c::P) a R (by rw [e];rfl)
  rintro ⟨u,h⟩ P a R e
  cases P with
  | nil => obtain ⟨rfl,rfl⟩ := List.cons.inj e;simpa using u
  | cons d P =>
    obtain ⟨rfl,k⟩ := List.cons.inj e
    simpa using h P a R k

theorem ledger_drop (h : Ledger A (P ++ R)) : Ledger (A ++ P) R := by
  intro U a T e
  simpa only [List.append_assoc] using h (P ++ U) a T (by rw [e,List.append_assoc])

theorem ledger_drop_gap (g : Gap w d A B) (h : Ledger B (R.map (move w d))) : Ledger A R := by
  intro P c T e p
  have u := g.append P
  have pub : Public (B ++ P.map (move w d) ++ [move w d c]) (B ++ P.map (move w d)).length := by
    simpa [Active] using (u.active [] c).mp (by simpa [Active] using p)
  have y := h _ _ _ (by rw [e,List.map_append,List.map_cons]) pub
  rw [u.len,← Phys.shift_cols] at y
  exact front_drop_gap u.start y

theorem budget_stable (x : ℕ) (a : Column) (l : x < z) (d : ℕ) : fees z d (budget x a) = budget x a := by
  rw [budget,max_def];split
  · apply early_fixed d (show x+1 ≤ z from l)
    intro v m
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp m
    exact earlyKeys _ _ _ (List.mem_map.mpr ⟨_,(List.takeWhile_prefix _).subset h,rfl⟩)
  exact fees_two _ _

theorem min_front (h : Line z c) : Front z (forest (closeLevel z c)) := by
  intro a e
  rw [close_eq] at e ⊢
  cases n : nextMin z c with
  | none => rw [n] at e;contradiction
  | some b =>
    rw [n] at e
    obtain rfl := Option.some.inj e
    have lo : two ≤ budget z b := le_max_left _ _
    refine min_limit (Nat.lt_succ_self z) ⟨fun i m => (direct_bound (next_line h n) i m).trans
      (le_max_right _ _),?_⟩ lo (fun _ l => budget_stable _ _ l _)
    rintro ⟨p,F⟩ y
    have m : (closeLevel z c)[0]? = some b := by rw [close_eq,n];rfl
    rcases chain_height m y with ⟨_,_,_,rfl⟩|⟨_,_,_,_,f⟩
    · exact gap_absent (Nat.le_succ _) _ _
    exact limit_mono (floor_limit f z) lo

theorem min_ledger (h : Line A.length c) : Ledger A (c::closeLevel A.length c) := by
  induction f : debt (priceRow A.length c) using Nat.strongRecOn generalizing A c with
  | ind i ih =>
    rw [ledger_cons]
    refine ⟨fun _ => min_front h,?_⟩
    rw [close_eq]
    cases n : nextMin A.length c with
    | none => simp [Ledger]
    | some a =>
      have k : debt (priceRow (A ++ [c]).length a) < i := by simpa using (debt_min n).trans_eq f
      have u : Line (A ++ [c]).length a := by simpa using next_line h n
      simpa using ih _ k u rfl

end R5Z.HistLocal
