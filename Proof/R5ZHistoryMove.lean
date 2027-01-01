import R5ZHistorySeal
/-! 补全在插入完整保护首列前后相同。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {w z : ℕ} {A B P S T : Stack} {H F : Forest} {c v : Column} {s : List Key}

structure Insertion (w : ℕ) (S T : Stack) : Prop where
  size : w < S.length
  len : T.length = S.length + 1
  active : ∀ P c, Active S P c ↔ Active T (P.map (move w 1)) (move w 1 c)

theorem insertion (h : Sound (A ++ [c])) (er : Early A.length s) (n : Noninc s) (k : two < s) :
    Insertion A.length (A ++ [c]) (receive A c s) := by
  refine ⟨by simp,by simp [receive],?_⟩
  intro P v
  have r := root_stack (P ++ [v]) h er n k
  let S := A ++ [c] ++ (P ++ [v])
  let T := crowned A c s (P ++ [v])
  let z := (A ++ [c]).length + P.length
  have l : z < S.length := by simp [z,S];omega
  have low : A.length ≤ z := by simp [z];omega
  have u : ∀ D, D ++ P ++ [v] = (D : Stack) ++ (P ++ [v]) := fun _ => List.append_assoc _ _ _
  rw [Active,Active,u,show (receive A c s ++ P.map (move A.length 1) ++ [move A.length 1 v]) = T by
    simp [T,receive,crowned],show (receive A c s).length + (P.map (move A.length 1)).length = z+1 by
      simp [receive,z];omega]
  refine ⟨?_,copy_public (root_copies r) l low⟩
  intro a
  have y := r.walk (Nat.zero_le _) (by simp [two,Noninc]) (by simp [two]) l a
  rw [dest,if_neg (fun t => k.not_ge t.2),fees_two,shiftVal,if_pos low] at y;exact y

theorem Insertion.append (a : Insertion w S T) (P : Stack) :
    Insertion w (S ++ P) (T ++ P.map (move w 1)) := by
  have h := a.size
  refine ⟨by simp;omega,by simp [a.len];omega,?_⟩
  intro Q c
  simpa only [Active,List.map_append,List.length_map,List.length_append,Nat.add_assoc,
    List.append_assoc] using a.active (P ++ Q) c

theorem Insertion.horizontal (a : Insertion w S T) (k : Horizontal S P c H) :
    Horizontal T (P.map (move w 1)) (move w 1 c) (shift w 1 H) := by
  have h := a.size
  cases k with
  | off m => rw [Phys.shift_cols,List.map_append]; exact .off (fun y => m ((a.active _ _).mpr y))
  | on m =>
    have e : shift w 1 (complete S.length P c) = complete T.length (P.map (move w 1)) (move w 1 c) := by
      rw [complete,complete,Phys.shift_cols,List.map_append,List.map_append,List.length_map,a.len,
        show S.length+1+P.length = S.length+P.length+1 by omega,
        moved_close 1 (by omega : w ≤ S.length+P.length)]
      rfl
    rw [e];exact .on ((a.active _ _).mp m)

theorem move_skip (h : w ≤ z) : Skip (z+1) (shift w 1 H) ↔ Skip z H := by
  have inj : Function.Injective (move w 1) := by
    intro a b eq
    have e : shift w 1 (forest [a]) = shift w 1 (forest [b]) := by simp only [Phys.shift_cols,List.map_singleton,eq]
    have m : forest [a] = forest [b] := le_antisymm
      (le_of_not_gt (fun t => (shift_lt_shift w 1).mpr t |>.ne e.symm))
      (le_of_not_gt (fun t => (shift_lt_shift w 1).mpr t |>.ne e))
    simpa [forest] using m
  have b : [(z+1,Tree.empty)] = move w 1 [(z,Tree.empty)] := by
    simp [move,mapCol_eq_map,shiftVal,h];rfl
  cases H with
  | node R =>
    cases R with
    | nil => simp [Skip,Tree.empty,shift,Tree.map,Tree.mapCols]
    | cons c R =>
      change Skip (z+1) (shift w 1 (forest (c::R))) ↔ _
      rw [Phys.shift_cols]
      simp only [Skip,forest,Tree.cols,Tree.empty,Tree.node.injEq,List.map_cons,List.head?_cons,
        reduceCtorEq,Option.some.injEq,false_or]
      unfold Tree.empty at b
      rw [b,inj.eq_iff]

theorem move_end (w p : ℕ) (l : Column) (H : Forest) :
    move w 1 (l ++ [(p,H)]) = move w 1 l ++ [(shiftVal w 1 p,shift w 1 H)] := by
  simp [move,mapCol_eq_map,shift]

theorem Insertion.close (a : Insertion w S T) (k : Closes S H F) :
    Closes T (shift w 1 H) (shift w 1 F) := by
  induction k generalizing T with
  | empty => exact .empty
  | @flat S P l p H G skip hor =>
    have le := a.size
    have r := a.horizontal hor
    rw [Phys.shift_cols,List.map_append,List.map_singleton,move_end]
    rw [move_end] at r
    exact .flat (by rw [List.length_map,a.len,show S.length+1+P.length = S.length+P.length+1 by omega,
      move_skip (by omega : w ≤ S.length+P.length)];exact skip) r
  | @deep S P l p H K G skip _ hor ih =>
    have le := a.size
    have r := a.horizontal hor
    have inner := ih ((a.append P).append [l ++ [(p,H)]])
    rw [Phys.shift_cols,List.map_append,List.map_singleton,move_end]
    rw [move_end] at r
    rw [List.map_singleton,move_end] at inner
    exact .deep (by rw [List.length_map,a.len,show S.length+1+P.length = S.length+P.length+1 by omega,
      move_skip (by omega : w ≤ S.length+P.length)];exact skip) inner r

end R5Z.History
