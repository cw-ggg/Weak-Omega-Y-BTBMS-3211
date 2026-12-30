import R5SeriesFigureCycleSpan

/-! 每个真实点先定位双列组数，再定位该组内的 ε 迭代次数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
namespace R5Series.Figure.Gate.Cycle
open R5Translator (EqualRank)
open Fall (Mark Read four)
open Wave (Real peak row row_zero row_succ row_width row_len)
variable {K j r n m i : ℕ} {p q s t : Data}

def point (s : Data) (n m : ℕ) := row (iterate s n) m

theorem first (s : Data) (n : ℕ) : point s n 0 = iterate s n := row_zero _

theorem start (s : Data) (m : ℕ) : point s 0 m = row s m := rfl

theorem succ (s : Data) (n m : ℕ) : point s n (m+1) = four (point s n m) := row_succ _ _

theorem floor (b : Mark K j r p s) (n m : ℕ) : Fall.Floor K (point s n m) := (blocks b n).floor m

theorem order_in (b : Mark K j r p s) (n : ℕ) : StrictMono (fun m => (point s n m).2) := (blocks b n).order

theorem initial (b : Mark K j r p s) (n : ℕ) : s.2 ≤ (iterate s n).2 := (order b).monotone (Nat.zero_le _)

theorem lower (b : Mark K j r p s) (n m : ℕ) : (iterate s n).2 ≤ (point s n m).2 := by
  have h := (order_in b n).monotone (Nat.zero_le m)
  change (point s n 0).2 ≤ _ at h;rw [first] at h;exact h

theorem higher (b : Mark K j r p s) (n m : ℕ) : (point s n m).2 < (iterate s (n+1)).2 := (blocks b n).under m

theorem ceiling (b : Mark K j r p s) (n m : ℕ) : (four (point s n m)).2 < (iterate s (n+1)).2 := by
  rw [← succ];exact higher b _ _

theorem cap (b : Mark K j r p s) (n m : ℕ) : (four (point s n m)).2 < (Ord.V (K+1) 2).val.val :=
  (ceiling b n m).trans (below b _).2

theorem point_short (b : Mark K j r p s) (n m : ℕ) : Short K (point s n m) :=
  ⟨.matched (floor b n m).matched.1,(higher b _ _).trans (below b _).2⟩

theorem crest_bound (b : Mark K j r p s) (h : t.2 < (crest s).2) : t.2 < (limit j r s).2 := by
  unfold limit;split
  · have e := (early b ‹_›).2;rw [limit,if_pos ‹_›] at e;exact h.trans e
  exact h

theorem locate_nat {α : Type} [LinearOrder α] {x : α} {f : ℕ → α} (l : f 0 ≤ x) (u : ∃ n, x < f (n+1)) :
    ∃ n, f n ≤ x ∧ x < f (n+1) := by
  refine ⟨_,?_,Nat.find_spec u⟩
  cases e : Nat.find u with
  | zero => exact l
  | succ n => exact le_of_not_gt (Nat.find_min u (show n < Nat.find u by omega))

theorem cut_into (b : Mark K j r p s) (a : Real K t) (l : s.2 ≤ t.2) (h : t.2 < (crest s).2) :
    ∃ n m, (point s n m).2 ≤ t.2 ∧ t.2 < (four (point s n m)).2 := by
  obtain ⟨z,q⟩ := ordinary a
  obtain ⟨i,k⟩ := cofinal b q (crest_bound b h)
  obtain ⟨n,d,f⟩ := locate_nat (f:=fun n => (iterate s n).2) l ⟨i,k.trans (order b (Nat.lt_succ_self _))⟩
  obtain ⟨m,g⟩ := (blocks b n).cofinal q f
  obtain ⟨r,w,u⟩ := locate_nat (f:=fun m => (point s n m).2)
    (by rw [first];exact d) ⟨m+1,g.trans_lt (order_in b n (Nat.lt_succ_self _))⟩
  exact ⟨n,r,w,by rw [← succ];exact u⟩

theorem iter_len (s : Data) (n : ℕ) : (iterate s n).1.length = s.1.length+2*n := by
  induction n with
  | zero => rw [iterate_zero,Nat.mul_zero,Nat.add_zero]
  | succ n ih => rw [iterate_succ,peak,List.length_append,ih,Nat.mul_succ,← Nat.add_assoc];rfl

theorem iter_width (s : Data) (n : ℕ) : width (iterate s n) = width s+2*n := by
  induction n with
  | zero => rw [iterate_zero,Nat.mul_zero,Nat.add_zero]
  | succ n ih => rw [iterate_succ,peak_width,ih,Nat.mul_succ,← Nat.add_assoc]

theorem point_len (s : Data) (n m : ℕ) : (point s n m).1.length = s.1.length+2*n+m := by rw [point,row_len,iter_len]

theorem point_width (s : Data) (n m : ℕ) : width (point s n m) = width s+2*n+m := by rw [point,row_width,iter_width]

end R5Series.Figure.Gate.Cycle
