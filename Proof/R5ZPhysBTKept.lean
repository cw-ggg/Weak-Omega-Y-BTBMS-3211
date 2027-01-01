import R5ZPhysBTRoot

/-! 保留列对较早根或未到本额的根，沿用原冻结界。 -/
set_option autoImplicit false
namespace R5Z.PhysBT
open BTBMS Scan Closure R5Z.BT

variable {w x p i : ℕ} {S T : Stack} {Q s : List Key}

theorem over_map {r : Row Key} (w d : ℕ) (a : Over r x Q) :
    Over (moved w d r) (shiftVal w d x) (fees w d Q) := by
  obtain ⟨i,h,l⟩ := a
  refine ⟨i,fun j hj => ?_,?_⟩
  · rw [moved_parent,h j hj]; rfl
  · rw [moved_due,fees_lt]; exact l

theorem Root.bill_hit (R : Root w s S T) :
    hit (read T (w+1)) s ∧ BT.rest (read T (w+1)) s = BT.rest (read S w) s := by
  have h := hit_amount (bill w s) (BT.rest (read S w) s)
  have p := pos_amount (bill w s) (BT.rest (read S w) s)
  rw [amount,keys_bill,nu_of_noninc R.sorted] at h p
  rw [R.crown,reply]; refine ⟨h,?_⟩
  unfold BT.rest at p ⊢
  rw [p,List.drop_left]

theorem Root.over (R : Root w s S T) (lo : Q < s) : Over (read T (w+1)) w (fees w 1 Q) := by
  have ne : s ≠ [] := by intro e; exact List.not_lt_nil _ (e ▸ R.high)
  have l := List.length_pos_iff.mpr ne
  rw [R.crown,reply]
  refine ⟨s.length-1,fun j hj => bill_at _ _ _ (by omega),?_⟩
  rw [due,cutQuery,keys_append,keys_bill,show s.length-1+1 = s.length by omega,
    List.take_left,nu_of_noninc R.sorted]
  have h := (fees_lt w 1 Q s).mpr lo
  rw [fees,early_fixed 1 le_rfl R.early] at h
  exact h

theorem Root.bottom (R : Root w s S T) : parent (read T (w+1)) 0 = some w :=
  (R.over R.high).choose_spec.1 0 (Nat.zero_le _)

theorem Root.through (R : Root w s S T) (hx : x ≤ w) (lo : x = w → Q < s)
    (hp : p < S.length) (a : Through S x Q p) : Through T x (fees w 1 Q) (shiftVal w 1 p) := by
  induction a with
  | @first p lt h =>
    have b := over_map w 1 h
    by_cases e : p = w
    · subst p
      rw [shiftVal,if_pos le_rfl]
      rw [shiftVal,if_neg lt.not_ge,(R.base w le_rfl).2,← (R.base w le_rfl).1] at b
      exact .next (Nat.lt_succ_self _) R.bottom (.first lt b)
    · rw [← R.read_at hp e] at b
      rcases hx.eq_or_lt with rfl | le
      · rw [show shiftVal x 1 x = x+1 by rw [shiftVal,if_pos le_rfl]] at b
        exact .next (show x+1 < shiftVal x 1 p by rw [shiftVal,if_pos lt.le]; omega) (b.choose_spec.1 0 (Nat.zero_le _))
          (.first (Nat.lt_succ_self _) (R.over (lo rfl)))
      · rw [show shiftVal w 1 x = x by rw [shiftVal,if_neg le.not_ge]] at b
        exact .first (lt.trans_le (le_shiftVal_D3 _ _ _)) b
  | @next p q lt h _ ih =>
    have tail := ih (lt.trans hp)
    by_cases e : p = w
    · subst p
      rw [shiftVal,if_pos le_rfl]
      rw [shiftVal,if_neg lt.not_ge] at tail
      rw [← (R.base w le_rfl).1] at h
      exact .next (Nat.lt_succ_self _) R.bottom (.next lt h tail)
    · refine .next ((ker_shiftVal_strictMono w 1) lt) ?_ tail
      rw [R.read_at hp e,moved_parent,h]; rfl

theorem Root.needed (R : Root w s S T) (hx : x ≤ w) {c : Column}
    (lo : x = w → due (row S.length c) i < s) (a : Needed S c i x) : Needed T (move w 1 c) i x := by
  simp only [Needed,R.len,moved_inner 1 R.size.le,moved_due,moved_parent]
  rcases a with h | ⟨p,b,l,u⟩ | late
  · rw [h,Option.map_some]
    rcases hx.eq_or_lt with rfl | le
    · rw [shiftVal,if_pos le_rfl]
      exact .inr (.inl ⟨_,rfl,Nat.succ_lt_succ R.size,.first (Nat.lt_succ_self _) (R.over (lo rfl))⟩)
    · rw [shiftVal,if_neg le.not_ge]; exact .inl rfl
  · rw [b,Option.map_some]
    exact .inr (.inl ⟨_,rfl,(shiftVal_le_D3 w 1 p).trans_lt (Nat.succ_lt_succ l),R.through hx lo l u⟩)
  · refine .inr (.inr (fun e => late ?_))
    have eq := (fees_inj w 1) (early_fixed 1 hx e)
    rwa [eq] at e

/-- 首遇可能在后体内。没有使用终局底体或当前整棵的较宽界。 -/
theorem Root.kept (R : Root w s S T) (hx : x ≤ w) {c : Column} {A V : Forest}
    {log : List (List Key × Forest)} (early : ∀ e ∈ log, Early x e.1)
    (lo : x = w → due (row S.length c) i < s) (e : Exit S c i x) (n : Needed S c i x)
    (old : Exit T (move w 1 c) i x → Needed T (move w 1 c) i x →
      Bound x A log T (move w 1 c) i V) : Bound x A log S c i (project w V) := by
  have u := R.exit hx e
  rw [dest,if_neg (fun h => (lo h.1).not_ge h.2)] at u
  have b := old u (R.needed hx lo n)
  rw [Bound,R.len,moved_inner 1 R.size.le,moved_due] at b
  exact (history_project hx R.size.le A V log early _).mpr b

/-- 恰等本额时，匹配退到 y 本列的真实命中，且 y 在这个额没有保护口。 -/
theorem Root.equal (R : Root w s S T) {c : Column} (q : due (row S.length c) i = s)
    (e : Exit S c i w) : Exit T (move w 1 c) i (w+1) ∧ due (row T.length (move w 1 c)) i = s ∧
      hit (read T (w+1)) s ∧ port (read T (w+1)) s = false := by
  have u := R.exit le_rfl e
  rw [q,dest,if_pos ⟨rfl,le_rfl⟩] at u
  refine ⟨u,?_,R.bill_hit.1,?_⟩
  · rw [R.len,moved_inner 1 R.size.le,moved_due,q,fees,early_fixed 1 le_rfl R.early]
  · rw [port,if_pos R.bill_hit.1]

end R5Z.PhysBT
