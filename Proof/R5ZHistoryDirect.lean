import R5ZPhysActual

/-! §6.4 中间表的同出口。只用本列排序、真实询问栈与实余串。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {S : Stack} {c u : Column} {R : Row Key} {i j p q x z : ℕ} {Q t : List Key}

theorem walk_le (w : Walk S Q x p) : x ≤ p := by
  induction w with
  | stop => exact le_rfl
  | next h _ _ ih => exact ih.trans h.le

theorem ordered (n : Noninc (tokens R)) (a : PhysBT.parent R i = some p)
    (b : PhysBT.parent R j = some q) (l : i ≤ j) : q ≤ p := by
  obtain ⟨u,f,rfl⟩ := Option.map_eq_some_iff.mp a
  obtain ⟨v,g,rfl⟩ := Option.map_eq_some_iff.mp b
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp f
  obtain ⟨k,rfl⟩ := List.getElem?_eq_some_iff.mp g
  have r : toLex R[j] ≤ toLex R[i] :=
    (List.pairwise_map.mp n).rel_get_of_le (a := ⟨_,h⟩) (b := ⟨_,k⟩) l
  exact (Prod.Lex.le_iff.mp r).elim le_of_lt (fun v => v.1.le)

theorem initial_bill (n : Noninc (tokens R)) (first : PhysBT.parent R 0 = some x)
    (last : PhysBT.parent R i = some p) (l : x ≤ p) : bill x (due R i) = R.take (i+1) := by
  have h : ∀ y ∈ R.take (i+1), y.1 = x := by
    intro y m
    obtain ⟨j,g⟩ := List.mem_iff_getElem?.mp m
    have k := (List.getElem?_eq_some_iff.mp g).1
    rw [List.length_take] at k
    rw [List.getElem?_take_of_lt (by omega)] at g
    have r : PhysBT.parent R j = some y.1 := by rw [PhysBT.parent,g];rfl
    exact le_antisymm (ordered n first r (Nat.zero_le _)) (l.trans (ordered n r last (by omega)))
  have b : bill x (keys (R.take (i+1))) = R.take (i+1) := by
    rw [bill,keys,List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro y m; exact Prod.ext (h y m).symm rfl
  have a := bill_sorted n (show bill x (keys (R.take (i+1))) <+: R by rw [b];exact List.take_prefix _ _)
  unfold keys at a
  rw [due,cutQuery,keys,← List.map_take,nu_of_noninc a]
  exact b

/-- 第一父恰为 x 时，同出口给出的是真实完整首列，包括最后的实余串。 -/
theorem direct_reply (n : Noninc (tokens (priceRow S.length c)))
    (first : PhysBT.parent (priceRow S.length c) 0 = some x) (e : Exit S c i x) :
    priceRow S.length c = reply x (PhysBT.read S x) (due (priceRow S.length c) i) := by
  obtain ⟨p,a,_,w,_,r⟩ := e
  rw [reply,initial_bill n first a (walk_le w),← r,List.take_append_drop]

theorem direct_column (n : Noninc (tokens (priceRow S.length c)))
    (first : PhysBT.parent (priceRow S.length c) 0 = some x) (e : Exit S c i x)
    (early : Early x (due (priceRow S.length c) i)) :
    c = headColumn x S.length (S[x]?.getD []) (due (priceRow S.length c) i) := by
  have ⟨_,_,h,w,_⟩ := e
  rw [← price_eq S.length,head_relative ((walk_le w).trans h.le) _ early]
  exact congrArg tokens (direct_reply n first e)

/-- 旧根在 Q 有实际欠额，恰在此处匹配的直接孩子的首段在新根不会形成欠额。 -/
theorem direct_mark (n : Noninc (tokens (priceRow S.length c)))
    (first : PhysBT.parent (priceRow S.length c) 0 = some x) (e : Exit S c i x)
    (m : mark (PhysBT.read S x) = some j)
    (eq : due (PhysBT.read S x) j = due (priceRow S.length c) i) :
    c = headColumn x S.length (S[x]?.getD []) (due (PhysBT.read S x) j) ∧
    Cleared (priceRow S.length c) (due (PhysBT.read S x) j) ∧
    port (priceRow S.length c) (due (PhysBT.read S x) j) = false ∧
    two < due (PhysBT.read S x) j := by
  have er : Early x (due (PhysBT.read S x) j) := due_early _
  have key := direct_reply n first e
  rw [← eq] at key
  refine ⟨eq.symm ▸ direct_column n first e (eq ▸ er),?_,?_,due_above m⟩
  · rw [key,reply]
    intro k t
    have l := mark_after_bill er _ t
    have len := (mark_spec t).1
    have h := cutQuery_strictMono (Nat.lt_succ_of_le l) (by rwa [keys_length] :
      k < (keys (bill x (due (PhysBT.read S x) j) ++ rest (PhysBT.read S x) (due (PhysBT.read S x) j))).length)
    have a : Noninc (due (PhysBT.read S x) j) := cutQuery_noninc _ _
    rw [cutQuery,keys_append,keys_bill,List.take_left,nu_of_noninc a] at h
    conv_rhs => rw [due,keys_append,keys_bill]
    exact h
  rw [key];exact no_port_reply _ _ (cutQuery_noninc _ _)

theorem exit_rest (e : Exit S c i x) :
    rest (priceRow S.length c) (due (priceRow S.length c) i) =
    rest (PhysBT.read S x) (due (priceRow S.length c) i) := by
  obtain ⟨_,a,_,_,_,r⟩ := e
  obtain ⟨_,h,_⟩ := Option.map_eq_some_iff.mp a
  rw [due_tail (List.getElem?_eq_some_iff.mp h).1];exact r

theorem no_port_below (n : Noninc (tokens R)) (a : PhysBT.parent R i = some p)
    (l : x ≤ p) (g : Noninc t) (er : Early x t) (b : t ≤ due R i) : port R t = false := by
  obtain ⟨_,h,_⟩ := Option.map_eq_some_iff.mp a
  have len := (List.getElem?_eq_some_iff.mp h).1
  rw [port]
  split
  · rfl
  rename_i miss
  have m : pos R t ≤ i := by
    by_contra! bad
    apply miss
    exact le_antisymm (cursor_spec _ _ g).1 (b.trans (cutQuery_mono _ bad))
  have k := m.trans_lt len
  have v : PhysBT.parent R (pos R t) = some R[pos R t].1 := by
    rw [PhysBT.parent,List.getElem?_eq_getElem k];rfl
  have lt := l.trans (ordered n v a m)
  rw [BT.g,rest,List.head?_drop,List.getElem?_eq_getElem k,Option.map_some]
  apply no_fine
  intro y u
  obtain ⟨H,rfl⟩ := er y u
  exact ⟨_,(key_remount lt H).symm⟩

/-- 较晚根的实际保护门若不使用间隙名，就一定高于 Q，且供应根的门及余串相同。 -/
theorem port_after (n : Noninc (tokens (priceRow S.length c))) (e : Exit S c i x)
    (g : Noninc t) (er : Early x t) (a : port (priceRow S.length c) t = true) :
    due (priceRow S.length c) i < t ∧ port (PhysBT.read S x) t = true ∧
    rest (priceRow S.length c) t = rest (PhysBT.read S x) t := by
  have ⟨_,b,_,w,_⟩ := e
  have l : due (priceRow S.length c) i < t := by
    by_contra! h
    rw [no_port_below n b (walk_le w) g er h] at a;contradiction
  exact ⟨l,(port_match _ _ (cutQuery_noninc _ _) g l (exit_rest e)).symm.trans a,
    rest_match _ _ (cutQuery_noninc _ _) g l.le (exit_rest e)⟩
end R5Z.History
