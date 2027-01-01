import R5ZStableManyBTSeam
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

theorem ledger_move (g : Gap w d A B) : Ledger B (R.map (move w d)) ↔ Ledger A R := by
  refine ⟨ledger_drop_gap g,?_⟩
  intro h P c T e pub
  obtain ⟨U,a,V,k,rfl,rfl,rfl⟩ := split_map e
  have u := g.append U
  have p : Public (A ++ U ++ [a]) (A ++ U).length := by
    simpa [Active] using (u.active [] a).mpr (by simpa [Active] using pub)
  intro c m
  rw [Tree.cols,List.head?_map] at m
  obtain ⟨b,y,rfl⟩ := Option.map_eq_some_iff.mp m
  have l := u.start
  have m0 := (limit_move (w:=w) (d:=d) (l.trans (Nat.le_succ _))).mpr (h _ _ _ k p _ y)
  rw [shiftVal,if_pos l,← budget_shift l,Phys.shift_cols] at m0
  rw [u.len,show (A ++ U).length+d+1=(A ++ U).length+1+d by omega];exact m0

theorem front_append (old : Front x (forest T)) (l : w ≤ x)
    (sz : x+1+T.length=w+d) (F : Forest) : Front x (forest (T ++ (shift w d F).cols)) := by
  intro a h
  rw [limit_append,unpack,sz]
  constructor
  · cases T with
    | nil => exact limit_empty _ _ _
    | cons => exact old _ h
  intro B c H v i m
  obtain ⟨b,rfl⟩ := movedColumn v
  obtain ⟨y,g,rfl⟩ := Option.map_eq_some_iff.mp m
  obtain ⟨j,k,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? g)
  rw [move,mapCol_eq_map] at k
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp k
  change w ≤ shiftVal w d u.1 at l
  change shiftVal w d u.1 + 1 + T.length = w+d at sz
  unfold shiftVal at l sz;split at l <;> split at sz <;> omega
theorem join_ledger (sound : Sound A) (pos : 0 < A.length) (left : Ledger A P)
    (right : Ledger A F.cols) :
    Ledger A (P ++ (shift A.length P.length F).cols) := by
  have more := (ledger_move (gap_insert sound pos P)).mpr right
  rw [← PhysBT.shift_cols] at more
  intro U c T e pub
  rcases List.append_eq_append_iff.mp e with ⟨W,rfl,y⟩|⟨W,r,y⟩
  · rw [← List.append_assoc] at pub ⊢;exact more _ _ _ y pub
  cases W with
  | nil => rw [List.append_nil] at r;subst U;simpa using more [] c T y.symm (by simpa using pub)
  | cons a W =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj y
    exact front_append (left _ _ _ r pub) (by simp) (by simp [r];omega) F
end R5ZStableManyBT
