import R5ZHistPrefixHigher
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}
variable {t : Patch}

theorem movedColumn (v : Place z (shift w d F) B c H) : ∃ a, c = move w d a := by
  obtain ⟨t,i,u⟩ := v
  generalize e : shift w d F = G at u
  induction u generalizing F with
  | here m =>
    rw [← e,PhysBT.shift_cols,List.getElem?_map] at m
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp m
    exact ⟨_,rfl⟩
  | down m r _ ih =>
    rw [← e,PhysBT.shift_cols,List.getElem?_map] at m
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp m
    rw [move,mapCol_eq_map,List.getElem?_map] at r
    obtain ⟨b,_,eq⟩ := Option.map_eq_some_iff.mp r
    exact ih (congrArg Prod.snd eq)

theorem clearOfImage (e : shift (x+1) d D = forest R) : Clear x (x+1+d) R := by
  intro B c F v q H m
  rw [← e] at v
  obtain ⟨a,rfl⟩ := movedColumn v
  rw [move,mapCol_eq_map] at m
  obtain ⟨u,_,t⟩ := List.mem_map.mp m
  have z : shiftVal (x+1) d u.1 = q := congrArg Prod.fst t
  unfold shiftVal at z;split at z <;> omega

theorem shiftTwice (x i j : ℕ) (F : Forest) : shift x i (shift x j F) = shift x (i+j) F := by
  have e := gap_comp i (le_refl x) (Nat.le_add_right x j) F
  rw [show x+j-x=j by omega,show x+j+i-x=i+j by omega] at e;exact e
end R5Z.HistPrefix
