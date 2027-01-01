import R5ZFullTowerBTTable
import R5ZFullPairRankBT
import R5ZFullBTPairMenu
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZFullTowerBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5ZStableBT R5ZStableCrownBT
open R5ZFullPairRank (pair row endSlot target headB)
open R5ZFullBTPair (D I pure_key last_key d_pos d_deg is_pure smaller)
variable {q m n k i : ℕ} {A B T : Stack} {b c : Column} {s : List Key}

def base (q : ℕ) : Column := List.replicate q (pair (q-1))
def ds (n : ℕ) := List.replicate n (D 0)
def billEnd (k : ℕ) := ds (k+1) ++ [I true]

theorem base_next (q : ℕ) : base (q+1) = cap q := rfl

theorem cap_key (q : ℕ) : priceRow (q+1) (cap q) = bill q (ds (q+1)) := by
  simp only [cap,priceRow,List.map_replicate,bill,ds]
  exact congrArg (List.replicate _) (congrArg (Prod.mk q) (pure_key (q+1) 0))

theorem base_key (q : ℕ) : priceRow q (base q) = bill (q-1) (ds q) := by
  cases q with
  | zero => rfl
  | succ q => exact cap_key q

theorem end_key (q k : ℕ) : priceRow (q+1) (row q k true) = bill q (billEnd k) := by
  simp only [R5ZFullPairRank.row,priceRow,List.map_replicate,List.map_append,bill,billEnd,ds,List.map_singleton]
  change List.replicate _ (q,relKey (q+1) (R5ZFullBTPair.pureH (q+1) 0)) ++
    [(q,relKey (q+1) (R5ZFullBTPair.lastH (q+1) true))] = _
  rw [pure_key,R5ZFullBTPair.last_key]

theorem ds_sort (n : ℕ) : Noninc (ds n) := by
  rw [Noninc,ds,List.pairwise_replicate];exact .inr le_rfl

theorem end_sort (k : ℕ) : Noninc (billEnd k) := by
  refine List.pairwise_append.mpr ⟨ds_sort _,List.pairwise_singleton _ _,?_⟩
  intro a h b j;rw [(List.mem_replicate.mp h).2,List.mem_singleton.mp j];exact (smaller _ _).le

theorem ds_early (q n : ℕ) : Early q (ds n) := by
  intro a h;rw [(List.mem_replicate.mp h).2];exact ⟨_,(pure_key q 0).symm⟩

theorem end_early (q k : ℕ) : Early q (billEnd k) := by
  intro a h;rcases List.mem_append.mp h with h|h
  · exact ds_early q _ a h
  rw [List.mem_singleton.mp h];exact ⟨_,(last_key q true).symm⟩

theorem not_mark (h : Early q s) : mark (bill q s) = none := by
  cases e : mark (bill q s) with
  | none => rfl
  | some j =>
    have a := (mark_spec e).1
    have l := mark_after_bill h [] (by simpa using e : mark (bill q s ++ []) = some j)
    simp [bill] at a;omega

theorem base_mark (q : ℕ) : mark (priceRow q (base q)) = none := by
  rw [base_key];exact not_mark (ds_early _ _)

theorem end_mark (q k : ℕ) : mark (priceRow (q+1) (row q k true)) = none := by
  rw [end_key];exact not_mark (end_early _ _)

theorem all_same (q : ℕ) (s : List Key) : (bill q s).takeWhile (fun x => x.1 == q) = bill q s := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [bill] at ih ⊢;exact ih

theorem cap_charge (q : ℕ) : charge q (priceRow (q+1) (cap q)) = ds (q+1) := by
  rw [cap_key,charge,all_same,amount,keys_bill,nu_of_noninc (ds_sort _)]

theorem end_charge (q k : ℕ) : charge q (priceRow (q+1) (row q k true)) = billEnd k := by
  rw [end_key,charge,all_same,amount,keys_bill,nu_of_noninc (end_sort _)]

theorem base_amount (q : ℕ) : amount (priceRow q (base q)) = ds q := by
  rw [base_key,amount,keys_bill,nu_of_noninc (ds_sort _)]

theorem cap_parent (q : ℕ) : PhysBT.parent (priceRow (q+1) (cap q)) 0 = some q := by
  rw [cap_key,ds,List.replicate_succ];rfl

theorem end_parent (q k : ℕ) : PhysBT.parent (priceRow (q+1) (row q k true)) 0 = some q := by
  rw [end_key,billEnd,ds,List.replicate_succ];rfl

theorem ds_lt : StrictMono ds := by
  apply strictMono_nat_of_lt_succ
  intro n;induction n with
  | zero => exact List.Lex.nil
  | succ n ih => exact List.Lex.cons ih

theorem end_lt (k : ℕ) : ds (k+1) < billEnd k := by
  unfold billEnd;generalize ds (k+1) = l
  induction l with
  | nil => exact List.Lex.nil
  | cons a l ih => exact List.Lex.cons ih

theorem reaches (h : q ≤ k) : ds (q+1) < billEnd k :=
  (ds_lt.monotone (Nat.succ_le_succ h)).trans_lt (end_lt k)

end R5ZFullTowerBT
