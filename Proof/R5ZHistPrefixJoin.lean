import R5ZHistPrefixOrder
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}
variable {t : Patch}

theorem pushClear (l : x ≤ z) (old : Clear p z R) (d : ℕ) :
    Clear (shiftVal x d p) (z+d) (R.map (move x d)) := by
  by_cases lt : p+1 ≤ z
  · obtain ⟨J,y⟩ := intervalImage old lt
    have pos : shiftVal x d p+1 ≤ z+d := by unfold shiftVal;split <;> omega
    apply intervalClear (D := if x ≤ p then shift x d J else J) _ pos
    rw [← Phys.shift_cols,← y]
    by_cases le : x ≤ p
    · rw [if_pos le,shiftVal,if_pos le,show p+d+1=p+1+d by omega,
        Nat.add_sub_add_right,shift_square (by omega)]
    rw [if_neg le,shiftVal,if_neg le]
    unfold shift;rw [treeMap_map];congr 1;funext q
    simp only [Function.comp_apply,shiftVal];split_ifs <;> omega
  intro B a F m q H u;unfold shiftVal;split <;> omega

theorem pushOrder (ord : Orderly z D) (d : ℕ) : Orderly (z+d) (shift z d D) := by
  intro B c R e p f
  rw [PhysBT.shift_cols] at e
  obtain ⟨U,a,T,y,rfl,rfl,rfl⟩ := split_map e
  obtain ⟨q,v,rfl⟩ := first_mapped f
  rw [List.length_map,show z+d+U.length=z+U.length+d by omega]
  exact pushClear (Nat.le_add_right z U.length) (ord _ _ _ y q v) d

theorem clearAppend (l : x ≤ p+1) (old : Clear p z R) (past : x+d = z+R.length) (D : Forest) :
    Clear p z (R ++ (shift x d D).cols) := by
  by_cases lt : p+1 ≤ z
  · obtain ⟨J,t0⟩ := intervalImage old lt
    apply intervalClear (D := forest (J.cols ++ (shift x (d-(z-(p+1))) D).cols)) _ lt
    have y : shift (p+1) (z-(p+1)) (shift x (d-(z-(p+1))) D) = shift x d D := by
      unfold shift;rw [treeMap_map];congr 1;funext q
      simp only [Function.comp_apply,shiftVal];split_ifs <;> omega
    rw [Phys.shift_cols,List.map_append,← PhysBT.shift_cols,← PhysBT.shift_cols,t0,y];rfl
  intro B a F m q H u;omega

theorem orderAppend (head : Orderly z D) (tail : Orderly z H)
    (hi : ∀ P c T, D.cols = P ++ c::T → ∀ p, paysFirst c p → z ≤ p+1) :
    Orderly z (forest (D.cols ++ (shift z D.cols.length H).cols)) := by
  intro P c T eq p pay
  change D.cols ++ _ = _ at eq
  rcases List.append_eq_append_iff.mp eq with ⟨W,r,y⟩|⟨W,r,y⟩
  · rw [r,List.length_append,← Nat.add_assoc];exact pushOrder tail D.cols.length _ _ _ y _ pay
  cases W with
  | nil =>
    rw [List.append_nil] at r;rw [← r]
    exact pushOrder tail D.cols.length [] _ _ y.symm _ pay
  | cons a W =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj y
    exact clearAppend (hi _ _ _ r _ pay) (head _ _ _ r _ pay)
      (by simp [r,Nat.add_assoc]) H
end R5Z.HistPrefix
