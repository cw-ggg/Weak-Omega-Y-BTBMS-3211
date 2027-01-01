import R5ZHistRunFence
/-! 最高额在一次真实门处向收到的根 y 转移。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x z i : ℕ} {A P : Stack} {a b c : Column} {D V : Forest} {s : List Key}

theorem gate_clear (u : ActualCap x b D) (h : FirstPay x D s)
    (g : port (priceRow x b) s = true) : Cleared (priceRow x b) s := by
  intro i m
  apply (cap_use u h m).lt_of_ne
  rintro rfl
  have y : hit (priceRow x b) (due (priceRow x b) i) := by
    have e : pos (priceRow x b) (due (priceRow x b) i) = i+1 := by
      apply cursor_unique (cutQuery_noninc _ _) (by rw [keys_length];exact (mark_spec m).1) le_rfl
      exact fun l => cutQuery_lt_succ _ l
    rw [hit,e];rfl
  rw [port,if_pos y] at g;contradiction

theorem marked_reply (R : Row Key) (er : Early x s) (n : Noninc s) (u : Cleared R s)
    (m : mark R = some i) :
    ∃ j, mark (reply x R s) = some j ∧ due (reply x R s) j = due R i ∧
      rest (reply x R s) (due (reply x R s) j) = rest R (due R i) := by
  have a : amount (bill x s) = s := by rw [amount,keys_bill,nu_of_noninc n]
  have h := rest_rebase R (bill x s) n a.le
  rw [a] at h
  apply resumed_match n (show rest R s = rest (reply x R s) s from h.symm) u _ m
  intro j k
  have t := mark_after_bill er _ k
  have len := (mark_spec k).1
  have lt := cutQuery_strictMono (Nat.lt_succ_of_le t) (by rwa [keys_length] :
    j < (keys (reply x R s)).length)
  rw [reply,cutQuery,keys_append,keys_bill,List.take_left,nu_of_noninc n] at lt
  rw [due,reply,keys_append,keys_bill]
  exact lt

theorem stopped {α : Type} {R : List α} {f : α → Bool}
    (t : (R.takeWhile f).length < R.length) : f R[(R.takeWhile f).length] ≠ true := by
  induction R with
  | nil => contradiction
  | cons v R ih =>
    by_cases h : f v = true
    · simp only [List.takeWhile_cons,h,if_true,List.length_cons,Nat.succ_lt_succ_iff] at t
      simpa [List.takeWhile_cons,h] using ih t
    simp [h]

theorem split_bill (e : Earlier (x+1) a) (n : Noninc (tokens (priceRow (x+1) a))) :
    ∃ T, priceRow (x+1) a = bill x (firstBill x a) ++ T ∧ ∀ u ∈ T, u.1 < x := by
  let R := priceRow (x+1) a
  let U := R.takeWhile (fun t => t.1 == x)
  obtain ⟨T,h⟩ := full_bill R x
  change bill x (firstBill x a) ++ T = R at h
  refine ⟨T,h.symm,?_⟩
  intro u m
  have k := first_parents e u (by change u ∈ R;rw [← h];exact List.mem_append.mpr (.inr m))
  apply k.lt_of_ne
  intro eq
  obtain ⟨j,g⟩ := List.mem_iff_getElem?.mp m
  have p : PhysBT.parent R ((bill x (firstBill x a)).length+j) = some x := by
    rw [← h,PhysBT.parent,← List.getElem?_drop,List.drop_left,g,Option.map_some,eq]
  have v : U.length ≤ (bill x (firstBill x a)).length+j := by
    simp only [bill,List.length_map,firstBill,keys_length];exact Nat.le_add_right _ _
  have t : U.length < R.length := by
    obtain ⟨_,s,_⟩ := Option.map_eq_some_iff.mp p
    exact v.trans_lt (List.getElem?_eq_some_iff.mp s).1
  have l : PhysBT.parent R U.length = some R[U.length].1 := by
    rw [PhysBT.parent,List.getElem?_eq_getElem t];rfl
  have r := le_antisymm (first_parents e _ (List.getElem_mem t)) (ordered n l p v)
  exact (stopped (R := R) (f := fun y => y.1 == x) t) (beq_iff_eq.mpr r)

def Receipt (x : ℕ) (b : Column) (D : Forest) := ∀ i, mark (priceRow x b) = some i →
  ∀ a, D.cols.head? = some a → firstBill x a = due (priceRow x b) i →
    tokens ((priceRow (x+1) a).drop (firstBill x a).length) ≤
      tokens (rest (priceRow x b) (firstBill x a))

theorem top_row (cap : ActualCap x b D) (rc : Receipt x b D)
    (ord : Rows (x+1) D) (m : mark (priceRow x b) = some i) (f : D.cols.head? = some a) :
    tokens (priceRow (x+1) a) ≤ tokens (reply x (priceRow x b) (due (priceRow x b) i)) := by
  obtain ⟨U,e⟩ := first_of f
  have n := ord [] a _ (by rw [e];exact here _ [] _ _)
  obtain ⟨T,y,r⟩ := split_bill n.1 n.2
  rcases (cap i m _ f).lt_or_eq with t|t
  · rw [y,reply];exact (higher_bill r t _).le
  have v := rc i m _ f t
  rw [y,← show (bill x (firstBill x a)).length = (firstBill x a).length from List.length_map _,List.drop_left] at v
  rw [y,reply,← t,tokens_append,tokens_append]
  generalize tokens (bill x (firstBill x a)) = W
  induction W with
  | nil => exact v
  | cons k W ih => exact List.cons_le_cons _ ih

theorem receive_cap (cap : ActualCap x b D) (pay : FirstPay x D s)
    (gate : port (priceRow x b) s = true) (er : Early x s) (n : Noninc s)
    (ord : Rows (x+1+1) V) (high : ActualCap (x+1) (headColumn x (x+1) b s) V)
    (rc : Receipt (x+1) (headColumn x (x+1) b s) V) : Ceiling x b V := by
  intro i m a f
  have e := head_relative (Nat.le_succ x) b er
  obtain ⟨j,g,d,r⟩ := marked_reply _ er n (gate_clear cap pay gate) m
  rw [← e] at g d r
  have u := top_row high rc ord g f
  rw [reply,r,d] at u
  exact u

end R5Z.HistRun
