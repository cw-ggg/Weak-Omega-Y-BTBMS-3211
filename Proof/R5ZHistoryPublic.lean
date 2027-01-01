import R5ZHistoryHosts
/-! 两根之间无需假设实槽相同。旧根公用时，右界插号后的公用查询可以直接退回。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x p d i : ℕ} {A S B P R T U : Stack} {a b c l : Column} {Q : List Key} {H F : Forest}

structure Buffer (x d : ℕ) (S T : Stack) : Prop where
  len : T.length = S.length + d
  size : x < S.length
  on : Public S x
  low : ∀ p < x, PhysBT.read T p = PhysBT.read S p
  high : ∀ p, x < p → p < S.length → PhysBT.read T (p+d) = moved x d (PhysBT.read S p)

theorem buffered (h : Public (A ++ [a]) A.length) (B : Stack) (b : Column) :
    Buffer A.length B.length (A ++ [a]) (A ++ B ++ [b]) := by
  refine ⟨by simp;omega,by simp,h,?_,?_⟩
  · intro p l
    rw [PhysBT.read,PhysBT.read,List.getElem?_append_left (by simp;omega : p < (A ++ B).length),
      List.getElem?_append_left l,List.getElem?_append_left l]
  intro p l k;simp at k;omega

theorem Buffer.append (h : Buffer x d S T) (P : Stack) :
    Buffer x d (S ++ P) (T ++ P.map (move x d)) := by
  have sz := h.size
  have ln := h.len
  refine ⟨by simp [ln];omega,by simp;omega,(Agree.refl S).public_tail sz h.on P,?_,?_⟩
  · intro p l
    rw [PhysBT.read,PhysBT.read,List.getElem?_append_left (by omega : p < T.length),
      List.getElem?_append_left (l.trans sz)]
    exact h.low _ l
  intro p l k
  rw [PhysBT.read,PhysBT.read]
  rcases lt_or_ge p S.length with v|v
  · rw [List.getElem?_append_left v,List.getElem?_append_left (by omega : p+d < T.length)]
    exact h.high _ l v
  rw [List.length_append] at k
  rw [List.getElem?_append_right (by omega : T.length ≤ p+d),List.getElem?_append_right v,
    List.getElem?_map,ln,Nat.add_sub_add_right,List.getElem?_eq_getElem (by omega : p-S.length < P.length)]
  exact moved_inner d l.le _

theorem Buffer.reflect (h : Buffer x d S T) (m : p < T.length) (y : Public T p) :
    Public S (retract x d p) := by
  induction y with
  | stop => rw [retract,if_pos (Nat.zero_le _)];exact .stop
  | @next p q l e _ ih =>
    have t := ih (l.trans m)
    rcases lt_or_ge p x with b|b
    · rw [h.low _ b] at e
      rw [retract,if_pos (l.trans b).le] at t
      rw [retract,if_pos b.le]
      exact .next l e t
    rcases le_or_gt p (x+d) with u|u
    · rw [show retract x d p = x by unfold retract;split <;> omega];exact h.on
    have ln := h.len
    have k := h.high (p-d) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : d ≤ p)] at k
    rw [k,← fees_two x d,moved_send] at e
    obtain ⟨r,v,rfl⟩ := Option.map_eq_some_iff.mp e
    rw [retract_shift] at t
    rw [show retract x d p = p-d by unfold retract;split <;> omega]
    exact .next (by unfold shiftVal at l;split at l <;> omega) v t

theorem Buffer.level (h : Buffer x d S T) (u : Local S R) : Local T (R.map (move x d)) := by
  intro P c X a e pub step
  obtain ⟨Q,v,Y,rfl,rfl,rfl,rfl⟩ := split_map e
  have k := h.size
  have l : T.length + (Q.map (move x d)).length = S.length+Q.length+d := by
    rw [h.len,List.length_map];omega
  rw [l] at step pub
  rw [moved_next d (by omega : x ≤ S.length+Q.length)] at step
  obtain ⟨b,f,rfl⟩ := Option.map_eq_some_iff.mp step
  have z := h.append (Q ++ v::Y)
  have old := z.reflect (by rw [z.len];simp : S.length+Q.length+d <
    (T ++ (Q ++ v::Y).map (move x d)).length) pub
  rw [← show shiftVal x d (S.length+Q.length) = S.length+Q.length+d by
    rw [shiftVal,if_pos (by omega)],retract_shift] at old
  obtain ⟨r,Z,rfl,t⟩ := u _ _ _ _ rfl old f
  exact ⟨_,_,rfl,shift_le_shift_D3 x d t⟩

theorem Buffer.seal (h : Buffer x d S T) (v : Sealed S F) : Sealed T (shift x d F) := by
  induction v generalizing T with
  | @node S R m _ ih =>
    rw [Phys.shift_cols]
    refine .node (h.level m) ?_
    intro P c X e v mem
    obtain ⟨Q,a,Y,rfl,rfl,rfl,rfl⟩ := split_map e
    rw [move,mapCol_eq_map] at mem
    obtain ⟨b,t,rfl⟩ := List.mem_map.mp mem
    exact ih Q a Y rfl b t ((h.append Q).append [a])

theorem sealed_upper (h : Public (A ++ [a]) A.length) (v : Sealed (A ++ [a]) F)
    (pre : A <+: S) (c : Column) : Sealed (S ++ [c]) (shift A.length (S.length-A.length) F) := by
  obtain ⟨B,rfl⟩ := pre
  rw [List.length_append,Nat.add_sub_cancel_left];exact (buffered h B c).seal v

theorem sealed_history {L : Log} (v : Sealed A F) (all : ∀ m ∈ L, Sealed A m.2) (Q : List Key) :
    Sealed A (history F L Q) := by
  rw [history]
  cases r : (L.filter (fun e => decide (e.1 ≤ Q))).getLast? with
  | none => exact v
  | some m => exact all m (List.mem_filter.mp (List.mem_of_getLast? r)).1

end R5Z.History
