import R5ZHistoryTail
/-! 把物理地址 `View` 在真实前列和内价处拆开。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {w p q z i : ℕ} {A B P R T : Stack} {H V F J K G : Forest} {c l : Column}

def Place (z : ℕ) (F : Forest) (B : Stack) (c : Column) (H : Forest) :=
  ∃ t j, View z F t j B c H

theorem here (z : ℕ) (P : Stack) (c : Column) (R : Stack) :
    Place z (forest (P ++ c::R)) P c (PhysBT.body (z+P.length) R) := by
  have m : (P ++ c::R)[P.length]? = some c := by
    rw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  have v := View.here (b := z) (F := forest (P ++ c::R)) m
  simp only [forest,Tree.cols,List.take_left,← List.drop_drop,List.drop_left,List.drop_succ_cons,List.drop_zero] at v
  exact ⟨_,_,v⟩

theorem inside (R : Stack) {a : Column} (m : (p,F) ∈ a)
    (k : Place (z+P.length+1) F B c H) :
    Place z (forest (P ++ a::R)) (P ++ [a] ++ B) c H := by
  obtain ⟨t,j,v⟩ := k
  obtain ⟨i,g⟩ := List.mem_iff_getElem?.mp m
  have e : (P ++ a::R)[P.length]? = some a := by
    rw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  rw [Nat.add_assoc] at v
  have u := View.down (F := forest (P ++ a::R)) e g v
  simp only [forest,Tree.cols,List.take_add_one,e,List.take_left,Option.toList_some] at u
  exact ⟨_,_,u⟩

theorem split_get {α : Type} {L : List α} {a : α} (g : L[i]? = some a) :
    L = L.take i ++ a :: L.drop (i+1) := by
  have y := List.take_append_drop (i+1) L
  rw [List.take_add_one,g,Option.toList_some,List.append_assoc] at y
  exact y.symm

theorem Place.cases' (v : Place z (forest R) B c H) :
    (∃ T, R = B ++ c::T ∧ H = PhysBT.body (z+B.length) T) ∨
    (∃ P a T p F U, R = P ++ a::T ∧ (p,F) ∈ a ∧ Place (z+P.length+1) F U c H ∧ B = P ++ [a] ++ U) := by
  obtain ⟨t,j,v⟩ := v
  cases v with
  | here e =>
    change R[j]? = some c at e
    have l := (List.getElem?_eq_some_iff.mp e).1
    exact .inl ⟨_,split_get e,by simp [Tree.cols,min_eq_left l.le]⟩
  | @down _ i k _ _ a b t U _ _ e f y =>
    change R[i]? = some a at e
    have l := (List.getElem?_eq_some_iff.mp e).1
    obtain ⟨p,F⟩ := b
    refine .inr ⟨_,_,_,_,_,U,split_get e,List.mem_of_getElem? f,?_,?_⟩
    · rw [List.length_take,min_eq_left l.le,Nat.add_assoc];exact ⟨_,_,y⟩
    simp [Tree.cols,List.take_add_one,e]

theorem Place.moveMany (v : Place z F B c H) (l : w ≤ z) (d : ℕ) :
    Place (z+d) (shift w d F) (B.map (move w d)) (move w d c) (shift w d H) := by
  obtain ⟨t,j,v⟩ := v
  induction v with
  | @here z F j c e =>
    have eq : (shift w d F).cols[j]? = some (move w d c) := by
      rw [PhysBT.shift_cols,List.getElem?_map,e];rfl
    have t := View.here (b := z+d) eq
    rw [PhysBT.shift_cols,← List.map_take,← List.map_drop,show z+d+j = z+j+d by omega,
      body_move d (by omega : w ≤ z+j)] at t
    exact ⟨_,_,t⟩
  | @down z i k j F a b t U c H e f _ ih =>
    obtain ⟨p,V⟩ := b
    obtain ⟨u,m,y⟩ := ih (by omega)
    have eq : (shift w d F).cols[i]? = some (move w d a) := by
      rw [PhysBT.shift_cols,List.getElem?_map,e];rfl
    have g : (move w d a)[k]? = some (shiftVal w d p,shift w d V) := by
      rw [move,mapCol_eq_map,List.getElem?_map,f];rfl
    rw [show z+(i+1)+d = z+d+(i+1) by omega] at y
    have r := View.down eq g y
    rw [PhysBT.shift_cols,← List.map_take] at r
    rw [List.map_append];exact ⟨_,_,r⟩

theorem empty_no_place (v : Place z Tree.empty B c H) : False := by
  obtain ⟨_,_,v⟩ := v
  cases v <;> simp [Tree.empty,Tree.cols] at *

theorem locate {a : Column} (e : P ++ a::T = B ++ c::R) :
    (∃ U, P = B ++ c::U ∧ R = U ++ a::T) ∨ (B = P ∧ c = a ∧ R = T) ∨
      (∃ U, B = P ++ [a] ++ U ∧ T = U ++ c::R) := by
  induction P generalizing B with
  | nil =>
    cases B with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e;exact .inr (.inl ⟨rfl,rfl,rfl⟩)
    | cons d B =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e;exact .inr (.inr ⟨B,rfl,rfl⟩)
  | cons d P ih =>
    cases B with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e;exact .inl ⟨P,rfl,rfl⟩
    | cons f B =>
      obtain ⟨rfl,h⟩ := List.cons.inj e
      rcases ih h with ⟨U,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨U,rfl,rfl⟩
      · exact .inl ⟨_,rfl,rfl⟩
      · exact .inr (.inl ⟨rfl,rfl,rfl⟩)
      exact .inr (.inr ⟨_,rfl,rfl⟩)

end R5Z.History
