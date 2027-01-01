import R5ZFullTowerBTGuard
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZFullTowerBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5ZStableBT R5ZStableCrownBT
open R5ZFullPairRank (pair row endSlot target headB)
open R5ZFullBTPair (D I pure_key last_key d_pos d_deg is_pure smaller)
variable {q m n k i : ℕ} {A B T : Stack} {b c : Column} {s : List Key}

theorem frozen (x : A.length = q) (l : q+m = k+1) {U : List Patch}
    (e : execute A (base q) (PhysBT.body q (rows q m)) = some U) (Q : List Key) :
    U = [] ∧ history (PhysBT.body q (rows q m)) (log q U) Q = forest (rows q m) ∧
    finalBody q (PhysBT.body q (rows q m)) U = forest (rows q m) := by
  obtain rfl := Option.some.inj (e.symm.trans (actual_history x l))
  rw [rows_body];exact ⟨rfl,rfl,rfl⟩

theorem low_bill (q : ℕ) (s : List Key) (r : Row Key) :
    lowGate (bill q (D 0 :: s)) r = lowDecision r q (D 0 :: s) false := by
  change lowGate ((q,D 0) :: bill q s) r = _
  rw [lowGate,if_neg (d_pos 0).ne',all_same,keys_bill]
  simp [bill]

theorem low_cap (q : ℕ) (r : Row Key) : lowGate (priceRow (q+1) (cap q)) r = none := by
  rw [cap_key,show ds (q+1) = D 0 :: ds q from rfl,low_bill]
  change lowDecision r q (ds (q+1)) false = _
  rw [lowDecision,drop_early (ds_early _ _) le_rfl]
  have e : (ds (q+1)).getLast? = some (D 0) := by simp [ds,List.getLast?_replicate]
  simp only [e,Option.getD_some,d_deg,↓reduceIte]

theorem low_end (k : ℕ) :
    lowGate (priceRow (k+2) (row (k+1) k true)) (priceRow (k+1) (base (k+1))) = some false := by
  rw [end_key,show billEnd k = D 0 :: (ds k ++ [I true]) from rfl,low_bill]
  change lowDecision _ _ (billEnd k) false = _
  rw [lowDecision,drop_early (end_early _ _) le_rfl]
  have e : (billEnd k).getLast? = some (I true) := List.getLast?_append_of_ne_nil _ (by simp)
  have a : grade (priceRow (k+1) (base (k+1))) = ds (k+1) := by
    rw [grade,if_neg,base_amount];rw [base_key,ds,List.replicate_succ];exact Bool.false_ne_true
  have b : I true ≠ pureFee (degree (I true)) := by decide +kernel
  simp only [e,Option.getD_some,if_neg b,firstDue,base_mark,Option.map_none,reduceCtorEq,↓reduceIte,a,end_lt]

theorem public_next (x : A.length = q) (p : Public (A ++ [b]) q)
    {r : Column} (e : c = R5ZFullPairRank.pair q :: r) :
    Public (A ++ [b] ++ [c]) (q+1) := by
  refine .next (Nat.lt_succ_self q) ?_ ((Agree.refl _).public_tail (by simp [x]) p [c])
  have l : (A ++ [b]).length = q+1 := by simp [x]
  rw [PhysBT.read,← l,read_prefix (List.prefix_refl _),l,e]
  exact R5ZStableInflate.send_at _ _ [] (by simp) (by simp) _ _ (.inr (R5ZFullBTPair.pos _ 0))

theorem quiet_pair (A : Stack) (q : ℕ) : Quiet A (R5ZFullPairRank.pair q).2.cols := quiet_two A (q+1)

theorem quiet_end (A : Stack) (q k : ℕ) : ∀ e ∈ row q k true, Quiet A e.2.cols := by
  intro e h;rcases List.mem_append.mp h with h|h
  · rw [(List.mem_replicate.mp h).2];exact quiet_pair _ _
  rw [List.mem_singleton.mp h]
  change Quiet A [HistStart.Bare.bar (q+1) 1]
  refine .cons (unmarked _ _ _) ?_ (guard_end _ _) (.inr ⟨q+1,Tree.empty,_,rfl,.inl rfl⟩) ?_ .nil
  · simp [pureTop,unmarked,Tree.cols]
  intro e m;rw [(List.mem_replicate.mp m).2];exact .nil

def parentRow (A : Stack) (c : Column) : Row Key :=
  let p := (c.head?.map Prod.fst).getD 0
  priceRow p (if p = 0 then [] else A[p]?.getD [])

theorem last_parent (x : A.length = k+1) :
    parentRow (A ++ [base (k+1)]) (row (k+1) k true) = priceRow (k+1) (base (k+1)) := by
  have a : (A ++ [base (k+1)])[k+1]?.getD [] = base (k+1) := by
    simpa only [x] using (read_prefix (List.prefix_refl (A ++ [base (k+1)])))
  rw [parentRow,R5ZFullPairRank.row,List.replicate_succ]
  exact congrArg (priceRow (k+1)) a

/-- 唯一执行 wrap 的情形在末行，非强制且正向无高列，逆向无后继。 -/
def LowIdle (A : Stack) (b : Column) (T : Stack) : Prop :=
  let gate := lowGate (priceRow A.length b) (parentRow A b)
  gate = none ∨ gate = some false ∧ top A.length [Tree.empty] T = [] ∧ T = []
end R5ZFullTowerBT
