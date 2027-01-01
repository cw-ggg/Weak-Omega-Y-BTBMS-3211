import R5ZFullBTPairNative
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFullBTPair
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT
open R5ZStableInflate (BTree BPacket RootTop)
open R5ZStableCrownBT

abbrev D (k : ℕ) := pureFee (k+1)
abbrev I (p : Bool) := relKey 0 (lastH 0 p)
abbrev short (k : ℕ) := [D k]
abbrev full (k : ℕ) (p : Bool) := [D k,I p]

theorem pure_key (z k : ℕ) : relKey z (pureH z k) = D k := by
  simp only [relKey,Tree.map,treeMapCols_eq_map,List.map_replicate,bar,treeMapCol_eq_map,
    lt_self_iff_false,ite_false,Nat.sub_self]
  rfl

theorem last_key (z : ℕ) (p : Bool) : relKey z (lastH z p) = I p := by
  cases p
  · rfl
  change relKey z (R5ZStableLineBT.height z 0) = _
  rw [R5ZStableLineBT.relative];rfl

theorem row_key (u k : ℕ) (p : Bool) : priceRow (u+1) (row u k p) = [(u,D k),(u,I p)] := by
  simp only [priceRow,row,List.map_cons,List.map_nil,pure_key,last_key]

theorem first_key (k : ℕ) : priceRow 1 (firstRow k) = [(0,D k)] := by
  simp only [priceRow,firstRow,List.map_cons,List.map_nil,pure_key]

theorem d_pos (k : ℕ) : Tree.empty < D k := pure_mono (Nat.succ_pos k)
theorem d_deg (k : ℕ) : degree (D k) = k+1 := by
  simp [degree,D,pureFee,Tree.cols]

theorem is_pure (k : ℕ) : positivePure (D k) = true :=
  decide_eq_true ⟨(d_pos k).ne',by rw [d_deg]⟩

theorem smaller (k : ℕ) (p : Bool) : I p < D k := by
  apply lt_of_lt_of_le (b:=pureFee 1)
  · cases p <;> decide +kernel
  exact pure_mono.monotone (by omega)

theorem sorted (k : ℕ) (p : Bool) : Noninc (full k p) := by
  simp [Noninc,full,(smaller k p).le]

theorem order (u k : ℕ) (p : Bool) : Noninc (tokens (priceRow (u+1) (row u k p))) := by
  rw [row_key]
  exact List.pairwise_cons.mpr ⟨fun t m => by rw [List.mem_singleton.mp m];exact
    (show toLex (u,I p) < toLex (u,D k) from Prod.Lex.lt_iff.mpr (.inr ⟨rfl,smaller k p⟩)).le,List.pairwise_singleton _ _⟩

theorem small_ok (x k : ℕ) : HistStart.KeyOK x (short k) := by
  refine ⟨List.pairwise_singleton _ _,List.Lex.rel (d_pos k),?_⟩
  intro h m;rw [List.mem_singleton.mp m];exact ⟨_,(pure_key x k).symm⟩

theorem big_ok (x k : ℕ) (p : Bool) : HistStart.KeyOK x (full k p) := by
  refine ⟨sorted k p,List.Lex.rel (d_pos k),?_⟩
  intro h m;rcases List.mem_cons.mp m with rfl|m
  · exact ⟨_,(pure_key x k).symm⟩
  rw [List.mem_singleton.mp m];exact ⟨_,(last_key x p).symm⟩

theorem billed (u k : ℕ) (p : Bool) : charge u (priceRow (u+1) (row u k p)) = full k p := by
  rw [row_key];simp [charge,amount,keys,nu_of_noninc (sorted k p)]

theorem first_mark (k : ℕ) : mark (priceRow 1 (firstRow k)) = none := by
  rw [first_key]
  have e : unpaid [(0,D k)] 0 = false := by
    change fine 0 (nu (short k)) = _
    rw [nu_of_noninc (small_ok 0 k).1,no_fine (small_ok 0 k).2.2]
  change (List.find? (unpaid [(0,D k)]) [0]) = none
  rw [List.find?_cons,e];rfl

theorem row_mark (u k : ℕ) (p : Bool) : mark (priceRow (u+1) (row u k p)) = none := by
  rw [row_key]
  have e : unpaid [(u,D k),(u,I p)] 0 = false := by
    change fine u (nu (short k)) = _
    rw [nu_of_noninc (small_ok u k).1,no_fine (small_ok u k).2.2]
  have a : unpaid [(u,D k),(u,I p)] 1 = false := by
    change fine u (nu (full k p)) = _
    rw [nu_of_noninc (sorted k p),no_fine (big_ok u k p).2.2]
  change (List.find? (unpaid [(u,D k),(u,I p)]) [0,1]) = none
  rw [List.find?_cons,e];simp [a]
end R5ZFullBTPair
