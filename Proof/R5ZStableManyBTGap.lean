import R5ZStableManyBTAddress
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

/-- 任意深度的真位置可反解改号，后体也逐字还原。 -/
theorem place_back (h : w ≤ z) (v : Place (z+d) (shift w d F) B c H) :
    ∃ U a G, Place z F U a G ∧ B = U.map (move w d) ∧ c = move w d a ∧ H = shift w d G := by
  induction n : sizeOf F using Nat.strongRecOn generalizing z B c H F with
  | ind m ih =>
    cases F with
    | node R =>
      rw [Phys.shift_cols] at v
      rcases v.cases' with ⟨T,y,rfl⟩|⟨P,a,T,p,K,U,y,k,u,rfl⟩
      · obtain ⟨U,a,G,rfl,rfl,rfl,rfl⟩ := split_map y
        refine ⟨_,_,_,here _ _ _ _,rfl,rfl,?_⟩
        rw [List.length_map,show z+d+U.length=z+U.length+d by omega,body_move d (by omega : w ≤ z+U.length)]
      obtain ⟨V,b,S,rfl,rfl,rfl,rfl⟩ := split_map y
      rw [move,mapCol_eq_map] at k
      obtain ⟨⟨q,J⟩,r,g⟩ := List.mem_map.mp k
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
      have l := List.sizeOf_lt_of_mem (show b ∈ V ++ b::S by simp)
      have j := List.sizeOf_lt_of_mem r
      rw [Tree.node.sizeOf_spec] at n
      rw [Prod.mk.sizeOf_spec] at j
      rw [List.length_map,show z+d+V.length+1=z+V.length+1+d by omega] at u
      obtain ⟨X,a,G,y,rfl,rfl,rfl⟩ := ih (sizeOf J) (by omega) (by omega) u rfl
      exact ⟨_,_,_,inside S r y,by simp,rfl,rfl⟩

theorem walk_back (h : w ≤ A.length) (len : R.length=A.length+d) (hi : p < (A ++ B).length)
    (v : Walk (R ++ B.map (move w d)) (fees w d Q) R.length (shiftVal w d p)) :
    Walk (A ++ B) Q A.length p := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    have l : A.length ≤ p := by
      have u := walk_le v
      rw [shiftVal] at u;split at u <;> omega
    generalize e : shiftVal w d p = k at v
    cases v with
    | stop =>
      rw [shiftVal,if_pos (h.trans l)] at e
      rw [show p=A.length by omega];exact .stop
    | next t s v =>
      rw [← e,stack_read h len l hi,moved_send] at s
      obtain ⟨q,u,rfl⟩ := Option.map_eq_some_iff.mp s
      rw [← e] at t
      have lt := (ker_shiftVal_strictMono w d).lt_iff_lt.mp t
      exact .next lt u (ih q lt (lt.trans hi) v)

theorem exit_back (h : w ≤ A.length) (len : R.length=A.length+d)
    (e : Exit (R ++ B.map (move w d)) (move w d c) i R.length) : Exit (A ++ B) c i A.length := by
  have z : (R ++ B.map (move w d)).length = (A ++ B).length+d := by simp [len];omega
  rw [Exit,z,moved_inner d (by simp;omega : w ≤ (A ++ B).length)] at e
  simp only [moved_due,moved_parent] at e
  obtain ⟨_,m,l,v,f,g⟩ := e
  obtain ⟨p,t,rfl⟩ := Option.map_eq_some_iff.mp m
  have y : p < (A ++ B).length := by rw [List.length_append] at l ⊢;rw [shiftVal] at l;split at l <;> omega
  have a := walk_back h len y v
  refine ⟨p,t,y,a,?_,?_⟩
  · intro u r
    rw [moved,← List.map_drop] at f
    have b := f _ (List.mem_map.mpr ⟨_,r,rfl⟩)
    change shiftVal w d u.1 < R.length at b
    rw [shiftVal] at b;split at b <;> omega
  have k := stack_read (B:=B) h len le_rfl ((walk_le a).trans_lt y)
  rw [shiftVal,if_pos h,← len] at k
  rw [k,moved_rest,moved,← List.map_drop] at g
  exact moved_inj w d g

theorem fourth_move (g : Gap w d A R) (h : Fourth A a F) : Fourth R (move w d a) (shift w d F) := by
  intro B c H i v t k
  rw [show (R ++ [move w d a]).length = (A ++ [a]).length+d by simp [g.len];omega] at v
  obtain ⟨U,b,G,l,rfl,rfl,rfl⟩ := place_back (by have := g.start;simp;omega) v
  obtain ⟨e,y,q⟩ := t
  rw [List.append_assoc,← List.map_singleton,← List.map_append] at e
  have r := exit_back g.start g.len e
  rw [← List.append_assoc] at r
  have z := moved_inner d (show w ≤ (A ++ [a] ++ U).length by have := g.start;simp;omega) b
  unfold PhysBT.row at z
  have len : (R ++ [move w d a] ++ U.map (move w d)).length = (A ++ [a] ++ U).length+d := by simp [g.len];omega
  rw [len,z,moved_due,g.len,move_ordinary g.start] at k
  rw [len,z,moved_due,← fees_two w d,fees_lt] at y
  have m := moved_inner d g.start a
  unfold PhysBT.row at m
  rw [len,z,moved_due,g.len,m] at q
  rw [len,g.len,Nat.add_sub_add_right,shift_square g.start]
  refine shift_le_shift_D3 _ _ (h _ _ _ _ l ⟨r,y,?_⟩ k)
  intro j u
  have a0 := q j (by rw [moved_mark];exact u)
  rw [moved_due,fees_lt] at a0;exact a0

theorem fourths_move (g : Gap w d A B) : FourthRows B (R.map (move w d)) ↔ FourthRows A R := by
  refine ⟨fourths_drop_gap g,?_⟩
  intro h P c T e pub
  obtain ⟨U,a,V,k,rfl,rfl,rfl⟩ := split_map e
  have u := g.append U
  have p : Public (A ++ U ++ [a]) (A ++ U).length := by
    simpa [Active] using (u.active [] a).mpr (by simpa [Active] using pub)
  rw [← Phys.shift_cols];exact fourth_move u (h _ _ _ k p)
end R5ZStableManyBT
