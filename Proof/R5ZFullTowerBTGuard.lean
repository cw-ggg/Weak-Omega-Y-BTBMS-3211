import R5ZFullTowerBTMenu
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZFullTowerBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5ZStableBT R5ZStableCrownBT
open R5ZFullPairRank (pair row endSlot target headB)
open R5ZFullBTPair (D I pure_key last_key d_pos d_deg is_pure smaller)
variable {q m n k i : ℕ} {A B T : Stack} {b c : Column} {s : List Key}

theorem hit_cap (h : i ≤ q) : port (priceRow q (base q)) (ds i) = false := by
  have h0 := hit_amount (bill (q-1) (ds i)) (bill (q-1) (ds (q-i)))
  rw [amount,keys_bill,nu_of_noninc (ds_sort _)] at h0
  have e : bill (q-1) (ds q) = bill (q-1) (ds i) ++ bill (q-1) (ds (q-i)) := by
    rw [bill,bill,bill,← List.map_append,ds,ds,ds,← List.replicate_add,Nat.add_sub_of_le h]
  rw [base_key,e,port,if_pos h0]

theorem guard_gt {D : Forest} (x : A.length = q) (d : D.cols = cap q :: T)
    (h : ds (q+1) < s) (n : Noninc s) (e : Early q s) :
    (Allowed A.length (base q) D s → top A.length s D.cols = []) ∧ Tick A (base q) D s none := by
  refine ⟨fun _ => by rw [x,d,stop_cap h.le],.skip ?_⟩
  rintro ⟨_,a⟩
  rw [x,d,bottom,stop_cap h.le,List.length_nil,List.drop_zero,List.head?_cons] at a
  have j : cap q = headColumn q (q+1) (base q) s := Option.some.inj a
  have t := head_relative (Nat.le_succ q) (base q) e
  rw [←j,cap_key,reply,rest_nil n ((ds_lt (Nat.lt_succ_self q)).trans h).le,List.append_nil] at t
  have b := congrArg keys t
  rw [keys_bill,keys_bill] at b;exact h.ne b

theorem guard_cap (x : A.length = q) (h : q ≤ k) (l : q+(m+1) = k+1) :
    GuardSkip A (base q) (forest (rows q (m+1))) := by
  intro s y;rw [x,menu_iff l] at y
  rcases y with ⟨i,_,rfl⟩|rfl
  · rcases lt_trichotomy i q with t|rfl|t
    · have off : ¬ Allowed A.length (base q) (forest (rows q (m+1))) (ds (i+1)) := by
        rintro ⟨a,_⟩;rw [x,hit_cap t] at a;contradiction
      exact ⟨fun a => (off a).elim,.skip fun a => off a.1⟩
    · have off : ¬ Allowed A.length (base i) (forest (rows i (m+1))) (ds (i+1)) := by
        rw [x,rows_succ];intro a
        exact a.2 (rest_nil (ds_sort _) (ds_lt (Nat.lt_succ_self _)).le) (again _ _)
      exact ⟨fun a => (off a).elim,.skip fun a => off a.1⟩
    exact guard_gt (T:=rows (q+1) m) x rfl (ds_lt (Nat.succ_lt_succ t)) (ds_sort _) (ds_early _ _)
  exact guard_gt (T:=rows (q+1) m) x rfl (reaches h) (end_sort _) (end_early _ _)

theorem last_stop (k : ℕ) : top (k+1) (billEnd k) [row (k+1) k true] = [] := by
  have t : test (k+1) (billEnd k) (k+2) (row (k+1) k true) = false := by
    rw [← Bool.not_eq_true,test_spec,TestHigh,end_parent,end_charge];simp
  simp [top,spanHigh,t]

theorem last_open (k : ℕ) :
    Allowed (k+1) (base (k+1)) (forest [row (k+1) k true]) (billEnd k) := by
  refine ⟨?_,fun _ => by rw [last_gate];simp⟩
  rw [port,if_neg]
  · rw [BT.g,rest_nil (end_sort _) (end_lt k).le];rfl
  intro h
  apply (end_lt k).not_ge
  unfold hit at h
  rw [← base_amount,← h]
  exact (cutQuery_mono _ (cursor_le_length (keys (priceRow (k+1) (base (k+1)))) (billEnd k))).trans_eq
    (by rw [cutQuery,List.take_length];rfl)

theorem guard_last (x : A.length = k+1) :
    GuardSkip A (base (k+1)) (forest [row (k+1) k true]) := by
  intro s y
  change s ∈ menu A.length (forest (rows (k+1) 0)) at y
  rw [x,menu_iff (q:=k+1) (m:=0) (k:=k) rfl] at y
  rcases y with ⟨i,h,rfl⟩|rfl
  · have off : ¬ Allowed A.length (base (k+1)) (forest [row (k+1) k true]) (ds (i+1)) := by
      rintro ⟨a,_⟩;rw [x,hit_cap (Nat.succ_le_succ h)] at a;contradiction
    exact ⟨fun a => (off a).elim,.skip fun a => off a.1⟩
  refine ⟨fun _ => by rw [x];exact last_stop _,
    .flat (P:=[]) (R:=[]) (V:=Tree.empty) (G:=Tree.empty) ?_ ?_ le_rfl⟩
  · rw [x]
    refine ⟨last_open _,(last_stop k).symm,?_,rfl⟩
    rw [bottom,Tree.cols,last_stop,History.crown,List.length_nil,Nat.add_zero,end_head];rfl
  change Closes _ (project A.length (shift A.length 1 Tree.empty)) Tree.empty
  rw [project_shift];exact .empty

theorem guard_rows (x : A.length = q) (l : q + m = k+1) :
    GuardSkip A (base q) (PhysBT.body q (rows q m)) := by
  rw [rows_body];cases m with
  | zero => rw [Nat.add_zero] at l;rw [l];exact guard_last (x.trans l)
  | succ m => exact guard_cap x (by omega : q ≤ k) l

theorem actual_history (x : A.length = q) (l : q+m = k+1) :
    execute A (base q) (PhysBT.body q (rows q m)) = some [] :=
  (guard_rows x l).run
end R5ZFullTowerBT
