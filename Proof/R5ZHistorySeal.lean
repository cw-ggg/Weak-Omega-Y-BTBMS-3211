import R5ZHistoryUnique
/-! 插入完整首列后，公用性、强制回复和各层闭合性从原件传递。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {w d x z : ℕ} {A S T R P : Stack} {F : Forest} {s : List Key} {c : Column}

theorem root_copies (r : Root w s S T) : Copies w 1 S T := by
  refine ⟨r.size,r.len,fun _ l ne => r.read_at l ne,r.base,?_⟩
  intro j le Q n p l a
  rcases Nat.eq_zero_or_pos j with h|h
  · subst j;exact a
  rw [show j = 1 by omega] at a
  by_cases e : Q = []
  · rw [e,PhysBT.send,if_neg (List.not_lt_nil _),BT.g,rest,List.head?_drop,pos,cursor_nil_right] at a
    have k := Option.some.inj (r.bottom.symm.trans a)
    omega
  have same : PhysBT.send (PhysBT.read T (w+1)) Q = some w ∨
      PhysBT.send (PhysBT.read T (w+1)) Q = PhysBT.send (PhysBT.read T w) Q := by
    rw [r.crown,(r.base w le_rfl).1,PhysBT.send,PhysBT.send,f_reply _ _ r.sorted n e,g_reply _ _ r.sorted n]
    split_ifs <;> simp
  exact (same.resolve_left (fun t => l.ne (Option.some.inj (a.symm.trans t)))).symm.trans a

theorem copied_stack (u : Copies w d S T) (R : Stack) :
    Copies w d (S ++ R) (T ++ R.map (move w d)) := by
  have l := u.size
  have b := u.len
  have keep (p : ℕ) (h : p ≤ w+d) : PhysBT.read (T ++ R.map (move w d)) p = PhysBT.read T p := by
    rw [PhysBT.read,List.getElem?_append_left (by omega : p < T.length)];rfl
  refine ⟨by simp;omega,by simp;omega,?_,?_,?_⟩
  · intro p h ne
    rcases lt_or_ge p S.length with lt|ge
    · rw [PhysBT.read,PhysBT.read,List.getElem?_append_left lt,List.getElem?_append_left
        (show shiftVal w d p < T.length by rw [shiftVal];split <;> omega)]
      exact u.read p lt ne
    have k : p-S.length < R.length := by rw [List.length_append] at h;omega
    rw [shiftVal,if_pos (l.le.trans ge),PhysBT.read,PhysBT.read,List.getElem?_append_right ge,
      List.getElem?_append_right (by omega : T.length ≤ p+d),b,Nat.add_sub_add_right,
      List.getElem?_map,List.getElem?_eq_getElem k]
    exact moved_inner d (l.le.trans ge) _
  · intro x h
    have e : PhysBT.read (S ++ R) x = PhysBT.read S x := by
      rw [PhysBT.read,List.getElem?_append_left (h.trans_lt l)];rfl
    rw [keep x (by omega),e];exact u.base x h
  · intro j h Q n p v
    rw [keep _ (by omega),keep _ (by omega)]
    exact u.cross j h Q n p v

theorem copy_public (u : Copies w d S T) (l : x < S.length) (h : w ≤ x)
    (a : Public T (x+d)) : Public S x := by
  have t : Walk T (fees w d two) 0 (shiftVal w d x) := by
    rw [fees_two,shiftVal,if_pos h];exact a
  have y := u.walk (Nat.zero_le _) (by simp [Noninc,two]) t (by rw [u.len,shiftVal,if_pos h];omega)
  rw [retract_shift] at y;exact y

theorem split_map {α β : Type} {f : α → β} {L : List α} {B C : List β} {b : β}
    (h : L.map f = B ++ b :: C) :
    ∃ U a V, L = U ++ a::V ∧ B = U.map f ∧ b = f a ∧ C = V.map f := by
  induction B generalizing L with
  | nil =>
    cases L with
    | nil => contradiction
    | cons a L =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      exact ⟨[],_,_,rfl,rfl,rfl,rfl⟩
  | cons b B ih =>
    cases L with
    | nil => contradiction
    | cons a L =>
      obtain ⟨rfl,k⟩ := List.cons.inj h
      obtain ⟨U,g,V,rfl,rfl,rfl,rfl⟩ := ih k
      exact ⟨a::U,g,V,rfl,rfl,rfl,rfl⟩

theorem local_move (u : Copies w d S T) (m : Local S R) : Local T (R.map (move w d)) := by
  intro P c X a e pub step
  obtain ⟨Q,v,Y,rfl,rfl,rfl,rfl⟩ := split_map e
  have k := u.size
  have l : T.length + (Q.map (move w d)).length = S.length+Q.length+d := by
    rw [u.len,List.length_map];omega
  rw [l] at step pub
  rw [moved_next d (by omega : w ≤ S.length+Q.length)] at step
  obtain ⟨b,f,rfl⟩ := Option.map_eq_some_iff.mp step
  have old := copy_public (copied_stack u (Q ++ v::Y)) (by simp :
    S.length+Q.length < (S ++ (Q ++ v::Y)).length) (by omega) pub
  obtain ⟨r,Z,rfl,t⟩ := m _ _ _ _ rfl old f
  refine ⟨_,_,rfl,?_⟩
  exact shift_le_shift_D3 w d t

theorem sealed_move (u : Copies w d S T) (h : Sealed S F) : Sealed T (shift w d F) := by
  induction h generalizing T with
  | @node S R m _ ih =>
    rw [Phys.shift_cols]
    refine .node (local_move u m) ?_
    intro P c X e v mem
    obtain ⟨Q,a,Y,rfl,rfl,rfl,rfl⟩ := split_map e
    rw [move,mapCol_eq_map] at mem
    obtain ⟨b,t,rfl⟩ := List.mem_map.mp mem
    exact ih Q a Y rfl b t (copied_stack (copied_stack u Q) [a])

def receive (A : Stack) (c : Column) (s : List Key) :=
  A ++ [c] ++ [headColumn A.length (A.length+1) c s]

theorem received (h : Sound (A ++ [c])) (er : Early A.length s) (n : Noninc s) (k : two < s)
    (sealed : Sealed (A ++ [c]) F) : Sealed (receive A c s) (shift A.length 1 F) := by
  have v := root_copies (root_stack [] h er n k)
  simp only [crowned,List.append_nil,List.map_nil] at v
  exact sealed_move v sealed

end R5Z.History
