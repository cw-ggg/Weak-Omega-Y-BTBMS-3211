import R5ZPhysDispatch

/-! 对实际补链，任意询问下删去所有补列。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {S T A B : Stack} {w d x p j : ℕ} {c : Column} {Q : List Key}

theorem chain_pair {i : ℕ} {u : Column} (h : (closeLevel w c)[i]? = some u) :
    ∃ z, (c :: closeLevel w c)[i]? = some z ∧ nextMin (w+i) z = some u := by
  induction i generalizing c w with
  | zero =>
    rw [close_eq] at h
    cases e : nextMin w c with
    | none => rw [e] at h;contradiction
    | some z => simp only [e,List.getElem?_cons_zero,Option.some.injEq] at h; exact ⟨c,rfl,h ▸ e⟩
  | succ i ih =>
    rw [close_eq] at h ⊢
    cases e : nextMin w c with
    | none => rw [e] at h;contradiction
    | some z =>
      simp only [e,List.getElem?_cons_succ] at h ⊢
      rw [show w+(i+1) = w+1+i by omega]; exact ih h

def filled (A : Stack) (c : Column) (d : ℕ) (B : Stack) := atCopy A c d (B.map (move A.length d))

theorem filled_get (A : Stack) (c : Column) (B : Stack) (hj : j ≤ d) (lim : d ≤ (closeLevel A.length c).length) :
    (filled A c d B)[A.length+j]? = (c :: closeLevel A.length c)[j]? := by
  have ex : filled A c d B = A ++ (c :: (closeLevel A.length c).take d ++ B.map (move A.length d)) := by
    simp [filled,atCopy,added]
  rw [ex,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  cases j with
  | zero => rfl
  | succ j =>
    rw [List.cons_append,List.getElem?_cons_succ,List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by rw [List.length_take]; omega),List.getElem?_take_of_lt hj]

theorem gap_back (len : d ≤ (closeLevel A.length c).length) (hj : j ≤ d)
    (n : Noninc Q) (a : PhysBT.send (PhysBT.read (filled A c d B) (A.length+j)) Q = some p) :
    A.length ≤ p ∨ PhysBT.send (PhysBT.read (filled A c d B) A.length) Q = some p := by
  induction j with
  | zero => exact .inr a
  | succ j ih =>
    have lt := lt_of_lt_of_le (Nat.lt_succ_self j) (hj.trans len)
    have get := List.getElem?_eq_getElem lt
    obtain ⟨z,r,k⟩ := chain_pair get
    rw [PhysBT.read,filled_get _ _ _ hj len,List.getElem?_cons_succ,get,
      Option.getD_some,← Nat.add_assoc] at a
    rcases next_back k n a with rfl | q
    · exact .inl (by omega)
    apply ih (by omega)
    rw [PhysBT.read,filled_get _ _ _ (by omega) len,r,Option.getD_some];exact q

structure Copies (w d : ℕ) (S T : Stack) : Prop where
  size : w < S.length
  len : T.length = S.length + d
  read : ∀ p < S.length, p ≠ w → PhysBT.read T (shiftVal w d p) = moved w d (PhysBT.read S p)
  base : ∀ x ≤ w, PhysBT.read T x = PhysBT.read S x ∧ moved w d (PhysBT.read S x) = PhysBT.read S x
  cross : ∀ j ≤ d, ∀ Q, Noninc Q → ∀ p < w,
    PhysBT.send (PhysBT.read T (w+j)) Q = some p → PhysBT.send (PhysBT.read T w) Q = some p

theorem filled_copies (B : Stack) (s : Sound (A ++ [c])) (len : d ≤ (closeLevel A.length c).length) :
    Copies A.length d (A ++ [c] ++ B) (filled A c d B) := by
  have l : (added A c d).length = d := by simp [added,min_eq_left len]
  have base (p : ℕ) (h : p ≤ A.length) :
      PhysBT.read (filled A c d B) p = PhysBT.read (A ++ [c] ++ B) p ∧
      moved A.length d (PhysBT.read (A ++ [c] ++ B) p) = PhysBT.read (A ++ [c] ++ B) p := by
    have hp : p < (A ++ [c]).length := by simp;omega
    rw [filled,atCopy,PhysBT.read,PhysBT.read,List.getElem?_append_left
      (by simp [l];omega : p < (A ++ [c] ++ added A c d).length),
      List.getElem?_append_left hp,List.getElem?_append_left hp]
    exact ⟨rfl,moved_old d h (s p hp)⟩
  refine ⟨by simp,by simp [filled,atCopy,l];omega,?_,base,?_⟩
  · intro p h ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · rw [shiftVal,if_neg lt.not_ge,(base _ lt.le).1,(base _ lt.le).2]
    have a : (A ++ [c]).length ≤ p := by simp;omega
    have b : (A ++ [c] ++ added A c d).length ≤ p+d := by simp [l];omega
    have eq : p+d - (A ++ [c] ++ added A c d).length = p - (A ++ [c]).length := by simp [l];omega
    have k : p-(A ++ [c]).length < B.length := by rw [List.length_append] at h;omega
    rw [filled,atCopy,PhysBT.read,PhysBT.read,shiftVal,if_pos gt.le,List.getElem?_append_right b,
      List.getElem?_append_right a,eq,List.getElem?_map,List.getElem?_eq_getElem k]
    exact moved_inner d gt.le _
  · intro j k Q n p h a
    exact (gap_back len k n a).resolve_left h.not_ge

def retract (w d z : ℕ) := if z ≤ w then z else max w (z-d)

@[simp] theorem retract_shift (w d z : ℕ) : retract w d (shiftVal w d z) = z := by
  unfold retract shiftVal; split_ifs <;> omega

theorem Copies.walk (l : Copies w d S T) (hx : x ≤ w) (n : Noninc Q)
    (a : Walk T (fees w d Q) x p) (hp : p < T.length) : Walk S Q x (retract w d p) := by
  induction a with
  | stop => rw [retract,if_pos hx]; exact .stop
  | @next p q lt e _ ih =>
    have tail := ih (lt.trans hp)
    by_cases k : w ≤ p ∧ p ≤ w+d
    · rw [show retract w d p = w by unfold retract; split <;> omega]
      rcases lt_or_ge q w with small|ge
      · rw [retract,if_pos small.le] at tail
        have y : PhysBT.send (PhysBT.read T w) (fees w d Q) = some q :=
          l.cross (p-w) (by omega) _ (fees_noninc _ _ n) _ small (by rw [Nat.add_sub_of_le k.1];exact e)
        rw [(l.base _ le_rfl).1,← (l.base _ le_rfl).2,moved_send] at y
        obtain ⟨r,s,rq⟩ := Option.map_eq_some_iff.mp y
        have yr : r = q := (ker_shiftVal_strictMono w d).injective
          (rq.trans (by rw [shiftVal,if_neg small.not_ge]))
        exact .next small (yr ▸ s) tail
      rw [show retract w d q = w by unfold retract;split <;> omega] at tail
      exact tail
    have size := l.size
    rw [l.len] at hp
    have out : shiftVal w d (retract w d p) = p := by
      unfold retract shiftVal;split_ifs <;> omega
    have b := l.read (retract w d p) (by unfold retract;split <;> omega)
      (by unfold retract;split <;> omega)
    rw [out] at b
    rw [b,moved_send] at e
    obtain ⟨r,y,rfl⟩ := Option.map_eq_some_iff.mp e
    rw [retract_shift] at tail
    exact .next ((ker_shiftVal_strictMono w d).lt_iff_lt.mp (lt.trans_eq out.symm)) y tail

theorem Copies.exit (l : Copies w d S T) (hx : x ≤ w) {i : ℕ}
    (a : Exit T (move w d c) i x) : Exit S c i x := by
  simp only [Exit,l.len,moved_inner d l.size.le,moved_due,moved_parent,moved,← List.map_drop] at a
  obtain ⟨p,e,h,path,before,tail⟩ := a
  obtain ⟨q,b,rfl⟩ := Option.map_eq_some_iff.mp e
  have size := l.size
  have lt : q < S.length := by rw [shiftVal] at h; split at h <;> omega
  have wlk := l.walk hx (cutQuery_noninc _ _) path (by rw [l.len];exact h)
  rw [retract_shift] at wlk
  refine ⟨q,b,lt,wlk,?_,?_⟩
  · intro a m
    have u := before _ (List.mem_map.mpr ⟨a,m,rfl⟩)
    exact (le_shiftVal_D3 _ _ a.1).trans_lt u
  · apply moved_inj w d
    rw [← moved_rest,(l.base x hx).2,← (l.base x hx).1]
    exact tail

end R5Z.Phys
