import R5ZHistStartLater
/-! 在首遇号以后再插入任意长的空隙，先上取还是先留空，得到相同的原子段。 -/
set_option autoImplicit false
namespace R5Z.HistStart
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}
variable {d w q : ℕ} {l : Column} {J : Forest}

theorem move_square (l : w ≤ x) (c : Column) :
    move (x+1) d (move w 1 c) = move w 1 (move x d c) := by
  have t := shift_square l 1 d (forest [c])
  simp only [Phys.shift_cols,List.map_singleton,forest,Tree.node.injEq,List.cons.injEq,and_true] at t
  exact t

theorem move_more (x d p : ℕ) (l c : Column) (H : Forest) :
    move x d (l ++ (p,H)::c) = move x d l ++ (shiftVal x d p,shift x d H)::move x d c := by
  simp [move,mapCol_eq_map,shift]

theorem hit_square (l : w < x) (h : Hit w V G) : Hit w (shift (x+1) d V) (shift x d G) := by
  induction h with
  | here P a H c R =>
    have u := Hit.here (w := w) (P.map (move x d)) (move x d a) (shift (x+1) d H)
      (move (x+1) d c) (R.map (move (x+1) d))
    simp only [original,lastBit,Phys.shift_cols,List.map_append,List.map_cons,List.map_nil,
      List.map_map,Function.comp_def,move_more,move_square l.le] at *
    simp only [move,mapCol_eq_map,List.map_nil,shiftVal,
      if_neg (show ¬x+1 ≤ w by omega),if_neg (show ¬x ≤ w from by omega)] at *
    exact u
  | @inside H K P a p c R _ ih =>
    have u := Hit.inside (P.map (move x d)) (move x d a) (shiftVal x d p) (move (x+1) d c)
      (R.map (move (x+1) d)) ih
    have eq : shiftVal (x+1) d (shiftVal w 1 p) = shiftVal w 1 (shiftVal x d p) := by
      unfold shiftVal;split_ifs <;> omega
    simp only [original,lastBit,Phys.shift_cols,List.map_append,List.map_cons,List.map_nil,
      List.map_map,Function.comp_def,move_more,move_square l.le] at *
    simp only [move,mapCol_eq_map,List.map_nil,eq,shift] at *
    exact u

theorem project_square (l : w < x) (v : Formed V) (d : ℕ) :
    project w (shift (x+1) d V) = shift x d (project w V) := by
  rcases crop w v with ⟨J,rfl⟩|⟨J,t⟩
  · rw [shift_square l.le,project_shift,project_shift]
  rw [t.project];exact (hit_square l t).project

end R5Z.HistStart
