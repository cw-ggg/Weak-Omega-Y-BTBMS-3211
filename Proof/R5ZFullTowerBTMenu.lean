import R5ZFullTowerBTTop
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZFullTowerBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5ZStableBT R5ZStableCrownBT
open R5ZFullPairRank (pair row endSlot target headB)
open R5ZFullBTPair (D I pure_key last_key d_pos d_deg is_pure smaller)
variable {q m n k i : ℕ} {A B T : Stack} {b c : Column} {s : List Key}

def Listed (k : ℕ) (s : List Key) := (∃ i, i ≤ k ∧ s = ds (i+1)) ∨ s = billEnd k

theorem fee_slot {x : ℕ} {a : List Key} (g : priceRow x c = bill q a) (ord : Noninc a)
    (plain : ∀ h ∈ a, h = D 0 ∨ h = I true) :
    s ∈ rowFees x c ↔ ∃ i, i < a.length ∧ s = a.take (i+1) := by
  rw [rowFees,g,List.mem_flatMap]
  have slot (h : ℕ × Key) (i : ℕ) (m : (h,i) ∈ (bill q a).zipIdx) :
      slotFees (bill q a) (h,i) = [a.take (i+1)] := by
    have e : h ∈ bill q a := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp m)
    obtain ⟨v,y,rfl⟩ := List.mem_map.mp e
    have n : v.cols[degree v]?.any (fun t => decide (2 ≤ t.length)) = false := by
      rcases plain v y with rfl|rfl <;> rfl
    simp only [slotFees,n,Bool.false_eq_true,↓reduceIte,due,cutQuery,keys_bill,
      nu_of_noninc (List.Pairwise.take ord)]
  constructor
  · rintro ⟨⟨h,i⟩,m,t⟩;rw [slot h i m] at t
    have l : i < (bill q a).length := (List.getElem?_eq_some_iff.mp
      (List.mem_zipIdx_iff_getElem?.mp m)).1
    exact ⟨i,by simpa [bill] using l,List.mem_singleton.mp t⟩
  rintro ⟨i,l,rfl⟩
  have m : ((bill q a)[i]'(by simpa [bill] using l),i) ∈ (bill q a).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem _)
  exact ⟨_,m,by rw [slot _ _ m];exact List.mem_cons_self⟩

theorem cap_fees (h : q ≤ k) (m : s ∈ rowFees (q+1) (cap q)) : Listed k s := by
  obtain ⟨i,l,rfl⟩ := (fee_slot (cap_key _) (ds_sort _) (fun _ e => .inl (List.mem_replicate.mp e).2)).mp m
  simp only [ds,List.length_replicate] at l
  exact .inl ⟨i,by omega,by rw [ds,List.take_replicate,min_eq_left l];rfl⟩

theorem end_fees (q k : ℕ) : s ∈ rowFees (q+1) (row q k true) ↔ Listed k s := by
  have a : ∀ h ∈ billEnd k, h = D 0 ∨ h = I true := by
    intro v m;rcases List.mem_append.mp m with m|m
    · exact .inl (List.mem_replicate.mp m).2
    exact .inr (List.mem_singleton.mp m)
  rw [fee_slot (end_key q k) (end_sort k) a]
  have len : (billEnd k).length = k+2 := by simp [billEnd,ds]
  have part (i : ℕ) (l : i ≤ k) : (billEnd k).take (i+1) = ds (i+1) := by
    rw [billEnd,List.take_append_of_le_length (by simp [ds,l]),ds,List.take_replicate,
      min_eq_left (Nat.succ_le_succ l)];rfl
  constructor
  · rintro ⟨i,l,rfl⟩;by_cases j : i ≤ k
    · exact .inl ⟨i,j,part i j⟩
    exact .inr (List.take_of_length_le (by omega))
  rintro (⟨i,l,rfl⟩|rfl)
  · exact ⟨i,by omega,(part i l).symm⟩
  exact ⟨k+1,by omega,(List.take_of_length_le len.le).symm⟩

theorem small_rows (q m : ℕ) : ∀ c ∈ rows q m, ∀ e ∈ c, R5ZFullBTPair.Small e.2 := by
  induction m generalizing q with
  | zero =>
    intro c h e t;rw [List.mem_singleton.mp h] at t
    rcases List.mem_append.mp t with t|t
    · rw [(List.mem_replicate.mp t).2];exact R5ZFullBTPair.pure_small _ 0
    rw [List.mem_singleton.mp t];exact R5ZFullBTPair.tail_small _ true
  | succ m ih =>
    intro c h e t;rw [rows_succ] at h;rcases List.mem_cons.mp h with rfl|h
    · rw [(List.mem_replicate.mp t).2];exact R5ZFullBTPair.pure_small _ 0
    exact ih _ _ h e t

theorem rows_fees (l : q + m = k+1) (e : rows q m = B ++ c::T)
    (h : s ∈ rowFees (q+1+B.length) c) : Listed k s := by
  induction m generalizing q B with
  | zero =>
    rw [Nat.add_zero] at l;subst q
    cases B with
    | nil =>
      obtain ⟨rfl,_⟩ := List.cons.inj e
      exact (end_fees (k+1) k).mp h
    | cons => simp [rows_zero] at e
  | succ m ih =>
    rw [rows_succ] at e
    cases B with
    | nil => obtain ⟨rfl,_⟩ := List.cons.inj e;exact cap_fees (q:=q) (by omega) h
    | cons b B =>
      rw [List.length_cons,show q+1+(B.length+1)=q+1+1+B.length by omega] at h
      exact ih (q:=q+1) (by omega) (List.cons.inj e).2 h

theorem rows_last (l : q + m = k+1) : ∃ B : Stack, B.length = m ∧
    rows q m = B ++ [row (k+1) k true] := by
  induction m generalizing q with
  | zero => rw [Nat.add_zero] at l;subst q;exact ⟨[],rfl,rfl⟩
  | succ m ih =>
    obtain ⟨B,h,e⟩ := ih (q:=q+1) (by omega)
    exact ⟨cap q :: B,by simp [h],by rw [rows_succ,e];rfl⟩

theorem menu_iff (l : q + m = k+1) : s ∈ menu q (forest (rows q m)) ↔ Listed k s := by
  have first : ((rows q m).head?.bind (fun a => PhysBT.parent (priceRow (q+1) a) 0)) = some q := by
    cases m with
    | zero => exact end_parent _ _
    | succ => exact cap_parent _
  rw [menu,Tree.cols,if_pos first,candidate_iff]
  constructor
  · rintro ⟨⟨B,c,F,v,t⟩,gt,_⟩
    obtain ⟨T,e⟩ := R5ZFullBTPair.surface (small_rows _ _) v t gt
    exact rows_fees l e t
  intro h
  obtain ⟨B,y,e⟩ := rows_last l
  rw [e]
  refine ⟨⟨_,_,_,History.here _ B _ [],?_⟩,?_⟩
  · rw [show q+1+B.length=k+1+1 by omega,end_fees];exact h
  rcases h with ⟨i,_,rfl⟩|rfl
  · exact ⟨List.Lex.rel (d_pos 0),ds_early _ _⟩
  exact ⟨List.Lex.rel (d_pos 0),end_early _ _⟩
end R5ZFullTowerBT
