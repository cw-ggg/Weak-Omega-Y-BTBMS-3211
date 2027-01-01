import R5ZChainDescent
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

variable {d : ℕ}

def endVal (d n : ℕ) := Vlast d+n*stride d

theorem end_bound (d n : ℕ) : d+5 < endVal d n := by
  have := hb d;unfold endVal Vlast;omega

theorem append_triple (d n : ℕ) : sequence d (n+1) = sequence d n ++ triple d (n+1) := by
  simp only [sequence,show List.range (n+1+1) = List.range (n+1) ++ [n+1] from List.range_succ,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

theorem end_sequence (d n : ℕ) : (sequence d n)[7+n*3]? = some (endVal d n) := by
  cases n with
  | zero => rfl
  | succ n =>
    have l : (sequence d n).length = 8+n*3 := by rw [← formula];exact width d n
    rw [append_triple,List.getElem?_append_right (by omega),l,show 7+(n+1)*3-(8+n*3) = 2 by omega];rfl

theorem ceiling (d n : ℕ) : ∃ a : GeneratedExpr,
    a.val.val = sequence d n ++ [endVal d n+d+3] := by
  let s := branch d (n+1)
  have g : d+5+(n+1)*stride d = endVal d n+d+3 := by
    rw [Nat.succ_mul];unfold endVal;have := hb d;unfold Vlast stride;omega
  refine ⟨⟨_,s.property.take ((sequence d n).length+1)⟩,?_⟩
  change (branch d (n+1)).val.val.take _ = _
  have h : (sequence d n ++ [endVal d n+d+3]) <+: (branch d (n+1)).val.val := by
    rw [formula,append_triple,triple,g];exact ⟨[d+5+H d+(n+1)*stride d,Vlast d+(n+1)*stride d],by simp⟩
  simpa using (List.prefix_iff_eq_take.mp h).symm

theorem between (d n v : ℕ) (l : 0 < v) (u : v ≤ endVal d n+d+3) :
    ∃ a : GeneratedExpr, a.val.val = sequence d n ++ [v] := by
  obtain ⟨a,e⟩ := ceiling d n
  rcases u.eq_or_lt with rfl|u
  · exact ⟨_,e⟩
  obtain ⟨t,b,c⟩ := OmegaY.PTO.lower_to e l u
  obtain ⟨k,h⟩ := a.property
  exact ⟨⟨t,k,h.trans (.of_desc c)⟩,b⟩

theorem forbid_three (e : A.Same (T d) 8) (o : A.Ordered) (l : 8 ≤ x) :
    ¬ Match A 3 A x 3 := by
  intro b
  have t : A G 2 x := (b (by decide : 2 < 3)).mp ((e (by decide : 3 < 8)).mpr (third_edge d))
  have k : ¬ A G 2 4 := fun p => (by decide : 2 ≠ 0) (mid d ((e (by decide : 4 < 8)).mp p)).2
  obtain ⟨j,g,v,_,p,_⟩ := o (by omega : 4 < x) (by decide : 2 < 4) t k
  have := (mid d ((e (by decide : 4 < 8)).mp p)).2;omega

theorem prefix_link (s : Expr) {u : ℕ} {xs : List ℕ} (e : s.val = sequence d n ++ u :: xs)
    (v : endVal d n < u) (r : ℕ) (l : r < 8+n*3)
    (b : Match (code s) r (code s) (8+n*3) r) : ∃ h, code s h r (r+1) := by
  have y : (sequence d n).length = 8+n*3 := by rw [← formula];exact width d n
  have p : Same (code s) (tilesAt d n) (8+n*3) := by
    rw [← board,← y];exact code_front e (tail':=[]) (by rw [formula,List.append_nil])
  have q : Same (code s) (T d) 8 := (p.restrict (by omega)).trans (R5Series.term_pre _ _)
  rcases lt_or_ge r 5 with k|k
  · rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,(q (by decide : 1 < 8)).mpr (first d).edge⟩
    · exact ⟨_,(q (by decide : 2 < 8)).mpr (second_edge d)⟩
    · exact ⟨_,(q (by decide : 3 < 8)).mpr (third_edge d)⟩
    · exact (forbid_three q (code_order _) (by omega) b).elim
    exact ⟨_,(q (by decide : 5 < 8)).mpr (fifth d).edge⟩
  rcases Nat.eq_or_lt_of_le l with g|g
  · apply rising_edge (by omega) (by rw [len,e,List.length_append,List.length_cons,y];omega) _ _ v
    · rw [e,List.getElem?_append_left (by omega),show r = 7+n*3 by omega,end_sequence]
    rw [e,show r+1 = 8+n*3 from g,← y,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  exact ⟨_,(p g).mpr (adjacent d n r k (by rw [tilesAt,R5Series.term_n,border];exact g))⟩

theorem new_site {s : Expr} {u : ℕ} {xs : List ℕ} (e : s.val = sequence d n ++ u :: xs)
    (v : endVal d n < u) : Loc (code s) (8+n*3) G := by
  have y : (sequence d n).length = 8+n*3 := by rw [← formula];exact width d n
  have p : Same (code s) (tilesAt d n) (8+n*3) := by
    rw [← board,← y];exact code_front e (tail':=[]) (by rw [formula,List.append_nil])
  have b := adjacent d n (6+n*3) (by omega) (by rw [tilesAt,R5Series.term_n,border];omega)
  rw [show 6+n*3+1 = 7+n*3 by omega] at b
  have t := dest ((p (by omega : 7+n*3 < 8+n*3)).mpr b)
  have a : 7+n*3+1 < len s := by rw [len,e,List.length_append,List.length_cons,y];omega
  obtain ⟨h,k⟩ := rising_edge (by omega) a (by rw [e,List.getElem?_append_left (by omega),end_sequence])
    (by rw [e,show 7+n*3+1 = (sequence d n).length by omega,List.getElem?_append_right le_rfl,Nat.sub_self];rfl) v
  rw [show 7+n*3+1 = 8+n*3 by omega] at k
  exact dest (Table.lower k t (minG k))
end
end R5ZChain
