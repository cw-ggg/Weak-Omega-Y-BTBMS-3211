import R5ZHistStartMove
/-! 将 History.Insertion.close 推广到弱不等式和任意宽度的 Gap。 -/
set_option autoImplicit false
namespace R5Z.HistStart
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}
variable {d w : ℕ} {S : Stack}

theorem skip_move (l : w ≤ z) : Skip (z+d) (shift w d H) ↔ Skip z H := by
  rw [Skip,Skip,start_move l]
  have e : shift w d H = Tree.empty ↔ H = Tree.empty := (shift_inj w d).eq_iff (b := Tree.empty)
  rw [e]

theorem move_end_many (w d p : ℕ) (a : Column) (H : Forest) :
    move w d (a ++ [(p,H)]) = move w d a ++ [(shiftVal w d p,shift w d H)] := move_more _ _ _ _ [] _

theorem gap_horizontal (a : Gap w d S T) (k : Horizontal S P c H) :
    Horizontal T (P.map (move w d)) (move w d c) (shift w d H) := by
  have h := a.start
  cases k with
  | off m => rw [Phys.shift_cols,List.map_append]; exact .off (fun y => m ((a.active _ _).mpr y))
  | on m =>
    have e : shift w d (complete S.length P c) = complete T.length (P.map (move w d)) (move w d c) := by
      rw [PhysBT.complete,PhysBT.complete,Phys.shift_cols,List.map_append,List.map_append,List.length_map,a.len,
        show S.length+d+P.length = S.length+P.length+d by omega,
        moved_close d (by omega : w ≤ S.length+P.length)]
      rfl
    rw [e];exact .on ((a.active _ _).mp m)

theorem gap_close (a : Gap w d S T) (k : Closes S H F) :
    Closes T (shift w d H) (shift w d F) := by
  induction k generalizing T with
  | empty => exact .empty
  | @flat S P l p H G skip hor =>
    have le := a.start
    have r := gap_horizontal a hor
    rw [Phys.shift_cols,List.map_append,List.map_singleton,move_end_many]
    rw [move_end_many] at r
    exact .flat (by rw [List.length_map,a.len,show S.length+d+P.length = S.length+P.length+d by omega,
      skip_move (by omega : w ≤ S.length+P.length)];exact skip) r
  | @deep S P l p H K G skip _ hor ih =>
    have le := a.start
    have r := gap_horizontal a hor
    have inner := ih ((a.append P).append [l ++ [(p,H)]])
    rw [Phys.shift_cols,List.map_append,List.map_singleton,move_end_many]
    rw [move_end_many] at r
    rw [List.map_singleton,move_end_many] at inner
    exact .deep (by rw [List.length_map,a.len,show S.length+d+P.length = S.length+P.length+d by omega,
      skip_move (by omega : w ≤ S.length+P.length)];exact skip) inner r

end R5Z.HistStart
