import R5ZPhysBTWalk

/-! 对真实 closeLevel，逐一证明间隙列低额查询的值。 -/
set_option autoImplicit false
namespace R5Z.PhysBT
open BTBMS Scan Closure R5Z.BT

theorem next_low {p : ℕ} {c a : Column} (step : nextMin p c = some a)
    {Q : List Key} (n : Noninc Q) (lo : Q ≤ two) : send (row (p+1) a) Q = some p := by
  simp only [nextMin] at step
  cases h : mark (priceRow p c) with
  | none => rw [h] at step; contradiction
  | some i =>
    simp only [h] at step
    split at step
    · contradiction
    · cases step
      rw [send,if_neg lo.not_gt,row,min_relative p c h,g,rest,List.head?_drop]
      apply bill_at
      let s := due (priceRow p c) i
      let r := shortRest p (rest (priceRow p c) s)
      have hs : Noninc s := cutQuery_noninc _ _
      have eq : amount (bill p s) = s := by rw [amount,keys_bill,nu_of_noninc hs]
      have u := pos_amount (bill p s) r
      have hit := hit_amount (bill p s) r
      rw [eq] at u hit
      by_contra! ge
      have le : pos (bill p s ++ r) s ≤ pos (bill p s ++ r) Q := by
        rw [u,bill,List.length_map]; exact ge
      have a := (cutQuery_mono _ le).trans ((cursor_spec _ _ n).1.trans lo)
      rw [show cutQuery (keys (bill p s ++ r)) (pos (bill p s ++ r) s) = s from hit] at a
      exact (due_above h).not_ge a

theorem chain_step {p j : ℕ} {c a : Column} (e : (closeLevel p c)[j]? = some a) :
    ∃ b, nextMin (p+j) b = some a := by
  induction j generalizing p c with
  | zero =>
    rw [close_eq] at e
    cases h : nextMin p c with
    | none => rw [h] at e; contradiction
    | some u => simp [h] at e; exact ⟨c,e ▸ h⟩
  | succ j ih =>
    rw [close_eq] at e
    cases h : nextMin p c with
    | none => rw [h] at e; contradiction
    | some u =>
      simp only [h,List.getElem?_cons_succ] at e
      rw [show p+(j+1) = p+1+j by omega]; exact ih e

def Sound (A : Stack) := ∀ p < A.length, Earlier p (A[p]?.getD [])

def added (A : Stack) (c : Column) (d : ℕ) := (closeLevel A.length c).take d

theorem chain_lift {A B : Stack} {c : Column} {d : ℕ} (base : Sound (A ++ [c]))
    (len : d ≤ (closeLevel A.length c).length) (shape : ∀ a ∈ B, HostShape A.length a) :
    Lift A.length d ((A ++ [c]) ++ B)
      (((A ++ [c]) ++ added A c d) ++ B.map (move A.length d)) := by
  have len' : (added A c d).length = d := by simp [added,min_eq_left len]
  constructor
  · simp
  · simp [len']; omega
  · intro p hp
    have h : p < (A ++ [c]).length := by simp; omega
    rw [read,read,List.getElem?_append_left (by simp [len']; omega : p < ((A ++ [c]) ++ added A c d).length),
      List.getElem?_append_left h,List.getElem?_append_left h]
    exact ⟨rfl,moved_old d hp (base p h)⟩
  · intro j hj Q n lo
    have h : A.length+j+1 < ((A ++ [c]) ++ added A c d).length := by simp [len']; omega
    have e : (A ++ [c]).length ≤ A.length+j+1 := by simp
    rw [read,List.getElem?_append_left h,List.getElem?_append_right e,
      show A.length+j+1 - (A ++ [c]).length = j by simp,added,List.getElem?_take_of_lt hj]
    have b := List.getElem?_eq_getElem (hj.trans_le len)
    obtain ⟨u,step⟩ := chain_step b
    rw [b]; exact next_low step n lo
  · intro p h k
    have a : (A ++ [c]).length ≤ p := by simp; omega
    have b : ((A ++ [c]) ++ added A c d).length ≤ p+d := by simp [len']; omega
    have e : p+d - ((A ++ [c]) ++ added A c d).length = p - (A ++ [c]).length := by
      simp [len']; omega
    have l : p-(A ++ [c]).length < B.length := by rw [List.length_append] at k; omega
    rw [read,read,List.getElem?_append_right a,List.getElem?_append_right b,e,List.getElem?_map,
      List.getElem?_eq_getElem l]
    exact ⟨moved_inner d h.le _,shape _ (List.getElem_mem l)⟩

end R5Z.PhysBT
