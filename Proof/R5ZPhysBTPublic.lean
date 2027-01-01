import R5ZPhysBTClose

/-! 公用性直接由实栈的两裸路径计算。正价处已超两裸，后续追加不再改变它。 -/
set_option autoImplicit false
namespace R5Z.PhysBT
open BTBMS Scan Closure R5Z.BT

private theorem last_high (l : List Key) {h : Key} (pos : Tree.empty < h) :
    two < nu (l ++ [h]) := by
  have n := nu_noninc (l ++ [h])
  have m : h ∈ nu (l ++ [h]) := by simp [nu_append_singleton,nuStep]
  generalize nu (l ++ [h]) = a at n m ⊢
  cases a with
  | nil => contradiction
  | cons b a =>
    apply List.cons_lt_cons_iff.mpr
    left
    rcases List.mem_cons.mp m with rfl | m
    · exact pos
    · exact pos.trans_le ((List.pairwise_cons.mp n).1 _ m)

private theorem pos_stop (l t : Row Key) (p : ℕ) {h : Key} (a : Tree.empty < h) :
    pos (l ++ (p,h)::t) two = pos l two := by
  have e : (keys (l ++ (p,h)::t)).take (keys l).length = keys l := by
    rw [keys_append,List.take_left]
  have b : two < cutQuery (keys (l ++ (p,h)::t)) ((keys l).length+1) := by
    rw [cutQuery,keys_append,List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
    exact last_high _ a
  have le := cursor_le_of_lt_cutQuery (by simp [two,Noninc] : Noninc two)
    (by simp [keys] : (keys l).length < (keys (l ++ (p,h)::t)).length) b
  have r := cursor_take (keys (l ++ (p,h)::t)) two (keys l).length
  rw [e,min_eq_right le] at r; exact r.symm

theorem public_send (z p : ℕ) (l t : Column) {H Y : Forest} (h : Tree.empty < H) (y : H ≤ Y) :
    send (row z (l ++ [(p,H)])) two = send (row z (l ++ (p,Y)::t)) two := by
  have a : Tree.empty < relKey z H := relKey_empty_lt (a := z) h
  have b : Tree.empty < relKey z Y := relKey_empty_lt (a := z) (h.trans_le y)
  simp only [send,lt_self_iff_false,if_false,g,BT.rest,List.head?_drop,row,priceRow,List.map_append,
    List.map_cons,List.map_nil,pos_stop _ _ _ a,pos_stop _ _ _ b]
  let r := priceRow z l
  have le : pos r two ≤ r.length := (cursor_le_length _ _).trans_eq (keys_length r)
  change parent (r ++ [(p,relKey z H)]) (pos r two) =
    parent (r ++ (p,relKey z Y)::row z t) (pos r two)
  rcases le.lt_or_eq with lt | eq
  · rw [parent,parent,List.getElem?_append_left lt,List.getElem?_append_left lt]
  · rw [parent,parent,eq,List.getElem?_append_right le_rfl,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl

abbrev Public (S : Stack) := Walk S two 0

structure Agree (A B : Stack) : Prop where
  size : A.length = B.length
  common : ∀ j < A.length, send (read A j) two = send (read B j) two

variable {A B : Stack}

theorem Agree.refl (A : Stack) : Agree A A := ⟨rfl,fun _ _ => rfl⟩

theorem Agree.append (e : Agree A B) (P : Stack) : Agree (A ++ P) (B ++ P) := by
  refine ⟨by simp [e.size],?_⟩
  intro j _
  rcases lt_or_ge j A.length with h | h
  · rw [read,read,List.getElem?_append_left h,List.getElem?_append_left (h.trans_eq e.size)]
    exact e.common j h
  · rw [read,read,List.getElem?_append_right h,List.getElem?_append_right (e.size.ge.trans h),e.size]

theorem Agree.snoc (e : Agree A B) {a b : Column} (same : send (row A.length a) two =
    send (row A.length b) two) : Agree (A ++ [a]) (B ++ [b]) := by
  refine ⟨by simp [e.size],?_⟩
  intro j l
  rcases lt_or_ge j A.length with h | h
  · rw [read,read,List.getElem?_append_left h,List.getElem?_append_left (h.trans_eq e.size)]
    exact e.common j h
  · simp at l
    rw [read,read,List.getElem?_append_right h,List.getElem?_append_right (e.size.ge.trans h),
      ← e.size,show j = A.length by omega,Nat.sub_self]
    exact same

theorem Agree.public_tail (e : Agree A B) {p : ℕ} (hp : p < A.length) (h : Public A p) (Y : Stack) :
    Public (B ++ Y) p := by
  induction h with
  | stop => exact .stop
  | @next p q lt a _ ih =>
    refine .next lt ?_ (ih (lt.trans hp))
    rw [read,List.getElem?_append_left (hp.trans_eq e.size)]
    exact (e.common p hp).symm.trans a

/-- 真实同层公用列只要求其下一列达到最低首列。 -/
def Local (A R : Stack) : Prop :=
  ∀ (P : Stack) c X a, R = P ++ c::X → Public (A ++ R) (A.length+P.length) →
    nextMin (A.length+P.length) c = some a → ∃ r Y, X = r::Y ∧ forest [a] ≤ forest [r]

theorem Local.closed {R : Stack} (h : Local A R) : Closed A.length (Public (A ++ R)) R := by
  refine ⟨h,?_⟩
  intro P c a X cut active g2
  refine .next (Nat.lt_succ_self _) ?_ active
  rw [send,if_neg (lt_irrefl _),read,cut,← List.append_assoc,List.getElem?_append_right
    (by simp : (A ++ P).length ≤ A.length + P.length + 1),List.length_append,Nat.add_sub_cancel_left]
  exact g2

end R5Z.PhysBT
