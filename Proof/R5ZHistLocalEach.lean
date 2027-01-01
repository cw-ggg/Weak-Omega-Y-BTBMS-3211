import R5ZHistLocalDebit
/-! 投影的旧 x 和旧 x+1 都会变成新 x。较晚的付款父只查其唯一原像。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem each_snoc (h : Each x z l Q)
    (f : p = x → OY.credit (amount (priceRow z l)) [relKey z K] ≤ Q) :
    Each x z (l ++ [(p,K)]) Q := by
  intro i m
  have e : priceRow z (l ++ [(p,K)]) = priceRow z l ++ [(p,relKey z K)] := List.map_append
  rw [PhysBT.parent,e] at m
  rcases lt_or_ge i (priceRow z l).length with t|t
  · rw [List.getElem?_append_left t] at m
    rw [e,due,cutQuery,keys_append,List.take_append_of_le_length (by rw [keys_length];exact t)]
    exact h _ m
  rw [List.getElem?_append_right t] at m
  obtain ⟨a,y,r⟩ := Option.map_eq_some_iff.mp m
  have len := (List.getElem?_eq_some_iff.mp y).1
  have i0 : i = (priceRow z l).length := by simp only [List.length_singleton] at len;omega
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? y)
  rw [i0,e,due,cutQuery,keys_append,← keys_length (priceRow z l),List.take_length_add_append]
  exact (Guard.nu_credit _ _).trans_le (f r)

theorem project_each (le : w ≤ x) (lt : x < A.length) (k : Last w l p J q H c R)
    (f : Finish (A ++ [l ++ [(p,K)]]) J K) (fund : Funded A Q)
    (h : Each (x+1) (A.length+1) (move w 1 l ++ (q,H)::c) (fees w 1 Q))
    (g : x = w → Each w (A.length+1) (move w 1 l ++ (q,H)::c) (fees w 1 Q)) :
    Each x A.length (l ++ [(p,K)]) Q := by
  have base := le.trans_lt lt
  apply each_snoc
  · apply (each_move (w := w) (d := 1) base.le).mp
    rw [shiftVal,if_pos le];exact each_prefix h
  intro e
  apply old_last base k f fund
  have y (u : ℕ) (m : q = u) (t : Each u (A.length+1) (move w 1 l ++ (q,H)::c) (fees w 1 Q)) :
      OY.credit (fees w 1 (amount (priceRow A.length l))) [relKey (A.length+1) H] ≤ fees w 1 Q := by
    unfold Each at t
    rw [priceRow,List.map_append,List.map_cons] at t
    have b := each_last (priceRow (A.length+1) (move w 1 l)) t m
    rw [move,amount_move 1 base.le] at b
    exact b
  have z : q = x+1 ∨ q = w ∧ x = w := by
    cases k with
    | found _ t =>
      rcases t with ⟨g0,g1,_⟩|⟨q0,_⟩
      · exact .inr ⟨g0,e.symm.trans g1⟩
      rw [q0,e,shiftVal,if_pos le];exact .inl rfl
    | whole q0 _ _ _ => rw [q0,e,shiftVal,if_pos le];exact .inl rfl
  exact z.elim (fun m => y _ m h) (fun b => y _ b.1 (g b.2))

theorem project_charge (le : w ≤ x) (lt : x < A.length) (k : Last w l p J q H c R)
    (f : Finish (A ++ [l ++ [(p,K)]]) J K) (fund : Funded A Q)
    (h : Charge (x+1) (A.length+1) (move w 1 l ++ (q,H)::c) (fees w 1 Q))
    (g : x = w → Charge w (A.length+1) (move w 1 l ++ (q,H)::c) (fees w 1 Q))
    (inner : Limit x (A.length+1) K Q) : Charge x A.length (l ++ [(p,K)]) Q := by
  refine ⟨project_each le lt k f fund h.1 (fun e => (g e).1),?_⟩
  rintro ⟨m,V⟩ u
  rcases List.mem_append.mp u with y|y
  · apply (limit_move (w := w) (d := 1) (by omega)).mp
    rw [shiftVal,if_pos le]
    exact h.2 (shiftVal w 1 m,shift w 1 V) (List.mem_append.mpr (.inl
      (by rw [move,mapCol_eq_map];exact List.mem_map.mpr ⟨_,y,rfl⟩)))
  rw [List.mem_singleton.mp y];exact inner

end R5Z.HistLocal
