import R5ZPhysBTRequired

/-! 旧号上取以前的保留列。由缩号后实路追到含完整首列 y 的旧栈。 -/
set_option autoImplicit false
namespace R5Z.PhysBT
open BTBMS Scan Closure R5Z.BT

structure Root (w : ℕ) (s : List Key) (S T : Stack) : Prop where
  size : w < S.length
  len : T.length = S.length + 1
  base : ∀ p ≤ w, read T p = read S p ∧ moved w 1 (read S p) = read S p
  inner : ∀ p, w < p → p < S.length → read T (p+1) = moved w 1 (read S p)
  crown : read T (w+1) = reply w (read S w) s
  early : Early w s
  sorted : Noninc s
  high : two < s

variable {w x p i : ℕ} {S T : Stack} {Q s : List Key}

def crowned (A : Stack) (c : Column) (s : List Key) (B : Stack) :=
  ((A ++ [c]) ++ [headColumn A.length (A.length+1) c s]) ++ B.map (move A.length 1)

theorem root_stack {A : Stack} {c : Column} (B : Stack) (base : Sound (A ++ [c]))
    (e : Early A.length s) (n : Noninc s) (hi : two < s) :
    Root A.length s ((A ++ [c]) ++ B) (crowned A c s B) := by
  unfold crowned
  let y := headColumn A.length (A.length+1) c s
  refine ⟨by simp,by simp; omega,?_,?_,?_,e,n,hi⟩
  · intro p hp
    have h : p < (A ++ [c]).length := by simp; omega
    rw [read,read,List.getElem?_append_left (by simp; omega : p < ((A ++ [c]) ++ [y]).length),
      List.getElem?_append_left h,List.getElem?_append_left h]
    exact ⟨rfl,moved_old 1 hp (base p h)⟩
  · intro p h k
    have a : (A ++ [c]).length ≤ p := by simp; omega
    have b : ((A ++ [c]) ++ [y]).length ≤ p+1 := by simp; omega
    have l : p-(A ++ [c]).length < B.length := by rw [List.length_append] at k; omega
    rw [read,read,List.getElem?_append_right a,List.getElem?_append_right b,
      show p+1 - ((A ++ [c]) ++ [y]).length = p - (A ++ [c]).length by simp,
      List.getElem?_map,List.getElem?_eq_getElem l]
    exact moved_inner 1 h.le _
  · rw [read,read,List.getElem?_append_left (by simp : A.length+1 < ((A ++ [c]) ++ [y]).length),
      List.getElem?_append_left (by simp : A.length < (A ++ [c]).length)]
    have z : A.length+1 = (A ++ [c]).length := by simp
    rw [List.getElem?_append_right z.ge,Nat.sub_eq_zero_of_le z.le,List.getElem?_append_right le_rfl,
      Nat.sub_self]
    exact head_relative (Nat.le_succ _) c e

def dest (w x : ℕ) (s Q : List Key) := if x = w ∧ s ≤ Q then w+1 else x

theorem Root.send_y (R : Root w s S T) (n : Noninc Q) (ne : Q ≠ []) :
    let P := fees w 1 Q
    send (read T (w+1)) P = some w ∨ send (read T (w+1)) P = send (read T w) P := by
  have N := fees_noninc w 1 n
  have E : fees w 1 Q ≠ [] := by simpa [fees]
  dsimp only
  rw [R.crown,(R.base w le_rfl).1,send,send,f_reply _ _ R.sorted N E,g_reply _ _ R.sorted N]
  split_ifs <;> simp

theorem Root.send_lt (R : Root w s S T) (n : Noninc Q) (ne : Q ≠ []) (lo : Q < s) :
    send (read T (w+1)) (fees w 1 Q) = some w := by
  have N := fees_noninc w 1 n
  have E : fees w 1 Q ≠ [] := by simpa [fees]
  have L := (fees_lt w 1 Q s).mpr lo
  rw [fees,early_fixed 1 le_rfl R.early] at L
  rw [R.crown,send,f_reply _ _ R.sorted N E,g_reply _ _ R.sorted N,if_pos L.le,if_pos L,ite_self]

theorem Root.read_at (R : Root w s S T) (hp : p < S.length) (ne : p ≠ w) :
    read T (shiftVal w 1 p) = moved w 1 (read S p) := by
  rw [shiftVal]
  split
  · exact R.inner p (by omega) hp
  · exact (R.base p (by omega)).1.trans (R.base p (by omega)).2.symm

theorem Root.walk (R : Root w s S T) (hx : x ≤ w) (n : Noninc Q) (ne : Q ≠ [])
    (hp : p < S.length) (a : Walk S Q x p) :
    Walk T (fees w 1 Q) (dest w x s Q) (shiftVal w 1 p) := by
  induction a with
  | stop =>
    rcases hx.eq_or_lt with rfl | h
    · rw [shiftVal,if_pos le_rfl,dest]
      split
      · exact .stop
      · exact .next (Nat.lt_succ_self _) (R.send_lt n ne (by grind)) .stop
    · rw [shiftVal,if_neg h.not_ge,dest,if_neg (by omega)]
      exact .stop
  | @next p q lt b _ ih =>
    have tail := ih (lt.trans hp)
    have small := (ker_shiftVal_strictMono w 1) lt
    by_cases e : p = w
    · subst p
      rw [shiftVal,if_pos le_rfl]
      have old : send (read T w) (fees w 1 Q) = some (shiftVal w 1 q) := by
        rw [(R.base w le_rfl).1,← (R.base w le_rfl).2,moved_send,b]; rfl
      rcases R.send_y n ne with a | a
      · exact .next (Nat.lt_succ_self _) a (.next (by rw [shiftVal,if_neg lt.not_ge]; exact lt) old tail)
      · exact .next (by simpa [shiftVal] using small) (a.trans old) tail
    · refine .next small ?_ tail
      rw [R.read_at hp e,moved_send,b]; rfl

theorem Root.rest (R : Root w s S T) (hx : x ≤ w) (n : Noninc Q) :
    BT.rest (read T (dest w x s Q)) (fees w 1 Q) = moved w 1 (BT.rest (read S x) Q) := by
  rw [← moved_rest,(R.base x hx).2,dest]
  split
  · rename_i h
    obtain ⟨rfl,le⟩ := h
    rw [R.crown]
    have bill_eq : amount (bill x s) = s := by rw [amount,keys_bill,nu_of_noninc R.sorted]
    have b := (time_iff 1 le_rfl R.early Q).mpr le
    have e := rest_rebase (read S x) (bill x s) (fees_noninc x 1 n) (bill_eq.le.trans b)
    rw [bill_eq] at e; exact e
  · rw [(R.base x hx).1]

theorem charged {r : Row Key} (b : parent r i = some p) : due r i ≠ [] := by
  obtain ⟨a,e,_⟩ := Option.map_eq_some_iff.mp b
  have lt := (List.getElem?_eq_some_iff.mp e).choose
  have more : cutQuery (keys r) i < due r i := cutQuery_lt_succ _ (by rw [keys_length]; exact lt)
  rintro eq
  rw [eq] at more; exact List.not_lt_nil _ more

theorem Root.exit (R : Root w s S T) (hx : x ≤ w) {c : Column} (e : Exit S c i x) :
    Exit T (move w 1 c) i (dest w x s (due (row S.length c) i)) := by
  obtain ⟨p,b,h,a,before,u⟩ := e
  simp only [Exit,R.len,moved_inner 1 R.size.le,moved_due,moved_parent,b,Option.map_some]
  refine ⟨_,rfl,?_,R.walk hx (cutQuery_noninc _ _) (charged b) h a,?_,?_⟩
  · rw [shiftVal]; split <;> omega
  · rw [moved,← List.map_drop]
    intro v m
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp m
    have lt := before v mem
    simp only [stepSlot,shiftVal,if_neg (lt.trans_le hx).not_ge,dest]
    split <;> omega
  · rw [R.rest (Q := due (row S.length c) i) hx (cutQuery_noninc _ _),moved,← List.map_drop,u]

end R5Z.PhysBT
