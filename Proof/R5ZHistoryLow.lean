import R5ZHistorySurvey
/-! 递入宿主有一笔确为正价。低询问在这笔或更早处已停，因而无需两份宿主相同。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {w p q z i : ℕ} {A B P R T U : Stack} {H V F J K G : Forest} {a b c l : Column}
    {Q : List Key}

theorem positive_charge (l : List Key) {h : Key} (pos : Tree.empty < h) :
    two < nu (l ++ [h]) := by
  have n := nu_noninc (l ++ [h])
  have m : h ∈ nu (l ++ [h]) := by simp [nu_append_singleton,nuStep]
  generalize nu (l ++ [h]) = a at n m ⊢
  cases a with
  | nil => contradiction
  | cons b a =>
    apply List.cons_lt_cons_iff.mpr
    left
    rcases List.mem_cons.mp m with rfl|m
    · exact pos
    exact pos.trans_le ((List.pairwise_cons.mp n).1 _ m)

theorem cursor_low (n : Noninc Q) (lo : Q ≤ two) (l t : Row Key) (p : ℕ) {h : Key}
    (a : Tree.empty < h) : pos (l ++ (p,h)::t) Q = pos l Q := by
  have e : (keys (l ++ (p,h)::t)).take (keys l).length = keys l := by rw [keys_append,List.take_left]
  have b : Q < cutQuery (keys (l ++ (p,h)::t)) ((keys l).length+1) := by
    rw [cutQuery,keys_append,List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
    exact lo.trans_lt (positive_charge _ a)
  have le := cursor_le_of_lt_cutQuery n
    (by simp [keys] : (keys l).length < (keys (l ++ (p,h)::t)).length) b
  have r := cursor_take (keys (l ++ (p,h)::t)) Q (keys l).length
  rw [e,min_eq_right le] at r;exact r.symm

theorem low_common (n : Noninc Q) (lo : Q ≤ two) (z p : ℕ) (l a b : Column)
    (h : H ≠ Tree.empty) (k : K ≠ Tree.empty) :
    PhysBT.send (priceRow z (l ++ (p,H)::a)) Q = PhysBT.send (priceRow z (l ++ (p,K)::b)) Q := by
  have u : Tree.empty < relKey z H := relKey_empty_lt (a := z) (Forest.empty_lt h)
  have v : Tree.empty < relKey z K := relKey_empty_lt (a := z) (Forest.empty_lt k)
  simp only [PhysBT.send,if_neg lo.not_gt,g,rest,List.head?_drop,priceRow,List.map_append,List.map_cons,
    cursor_low n lo _ _ _ u,cursor_low n lo _ _ _ v]
  rcases ((cursor_le_length _ _).trans_eq (keys_length (priceRow z l)) : pos (priceRow z l) Q ≤ _).eq_or_lt with e|e
  · change pos (l.map _) Q = (l.map _).length at e
    rw [e,List.getElem?_append_right le_rfl,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  change pos (l.map _) Q < (l.map _).length at e
  rw [List.getElem?_append_left e,List.getElem?_append_left e]

theorem send_shared (n : Noninc Q) (h : Shared w a b) (z : ℕ)
    (k : b = move w 1 a ∨ Q ≤ two) :
    PhysBT.send (priceRow z (move w 1 a)) Q = PhysBT.send (priceRow z b) Q := by
  rcases h with rfl|⟨L,p,H,K,s,t,rfl,rfl,y,v⟩
  · rfl
  rcases k with k|k
  · rw [k]
  have r : move w 1 (L ++ (p,H)::s) =
      move w 1 L ++ (shiftVal w 1 p,shift w 1 H)::move w 1 s := by
    simp [move,mapCol_eq_map,shift]
  rw [r];exact low_common n k _ _ _ _ _ (shift_present _ y) v

end R5Z.History
