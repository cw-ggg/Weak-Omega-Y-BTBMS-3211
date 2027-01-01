import R5ZFullTowerBTGate
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZFullTowerBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5ZStableBT R5ZStableCrownBT
open R5ZFullPairRank (pair row endSlot target headB)
open R5ZFullBTPair (D I pure_key last_key d_pos d_deg is_pure smaller)
variable {q m n k i : ℕ} {A B T : Stack} {b c : Column} {s : List Key}

theorem top_end (h : q ≤ k) : top q (ds (q+1)) [row q k true] = [row q k true] := by
  have t : test q (ds (q+1)) (q+1) (row q k true) = true := by
    rw [test_spec];right;rw [end_charge];exact reaches h
  simp [top,spanHigh,t]

theorem high_again (h : q ≤ k) :
    top (q+1) (ds (q+1)) [row (q+1) k true] = [row (q+1) k true] := by
  have t : test (q+1) (ds (q+1)) (q+2) (row (q+1) k true) = true := by
    rw [test_spec];right;rw [end_charge];exact reaches h
  simp [top,spanHigh,t]

theorem stop_cap (h : ds (q+1) ≤ s) (T : Stack) : top q s (cap q :: T) = [] := by
  have t : test q s (q+1) (cap q) = false := by
    rw [← Bool.not_eq_true,test_spec,TestHigh,cap_parent,cap_charge];simp [h.not_gt]
  simp [top,spanHigh,t]

theorem body_end_row (q k : ℕ) : PhysBT.body q [row q k true] = forest [row q k true] := by
  have b : PhysBT.below q (row q k true) = true := by
    rw [R5ZFullPairRank.row,List.replicate_succ];exact decide_eq_true (le_refl q)
  simp [PhysBT.body,b]

theorem shifted (q k : ℕ) : shift q 1 (forest [row q k true]) = forest [row (q+1) k true] := by
  simp only [shift,Tree.map,treeMapCols_eq_map,treeMapCol_eq_map,R5ZFullPairRank.row,
    List.map_append,List.map_replicate,List.map_cons,List.map_nil,R5ZFullPairRank.pair,endSlot,
    shiftVal,le_refl,↓reduceIte,Nat.le_succ]
  rfl

theorem trial (q k : ℕ) (s : List Key) : Drops q s (q+2) (shift q 1 (forest [row q k true]))
    (forest [row (q+1) k true]) := by
  rw [shifted];refine .inr ⟨?_,rfl⟩
  rintro ⟨V,v⟩
  obtain ⟨B,a,g,e,_⟩ := v.layout 0
  obtain ⟨R,t⟩ := final_layout 0 [] (List.replicate (k+1) (pair (q+1)))
  have u := t (q+1) (.node [[(q+2,Tree.empty)]])
  let w := finalAtom 0 (List.replicate (k+1) (pair (q+1))) (q+1)
  change gwordAt 0 (forest [row (q+1) k true]) = R ++ ([w] ++ [finalAtom 1 [] (q+2)]) at u
  rw [u,← List.append_assoc] at e
  have h := congrArg BT.parent (List.append_singleton_inj.mp e).2
  rw [final_parent] at h
  change (↑(q+2) : WithBot ℕ) = WithBot.map (shiftVal q 1) (BT.parent a) at h
  rw [g] at h
  change (↑(q+2) : WithBot ℕ) = ↑(shiftVal q 1 q) at h
  have bad := WithBot.coe_injective h
  simp [shiftVal] at bad

/-- 最高档整段升号。本分支没有余段，故不会压制候选冠。 -/
def Push (q : ℕ) (b : Column) (R L : Stack) : Prop :=
  mark (priceRow q b) = none ∧
  match pureTop q b (forest R) with
  | none => L = R
  | some s => R ≠ [] ∧ top q s R = R ∧ ∃ V,
      Drops q s (q+2) (shift q 1 (forest R)) V ∧ L = headColumn q (q+1) b s :: V.cols

/-- 逆最高档按收到的冠重新定价。仅接受复算后整个后体逐列相等的切除。 -/
def Pop (q : ℕ) (b : Column) (L R : Stack) : Prop :=
  mark (priceRow q b) = none ∧
  match pureTop q b (forest L) with
  | none => R = L
  | some s => top q s L = [] ∧ L.head? = some (headColumn q (q+1) b s) ∧
      let G := project q (forest (top (q+1) s L.tail))
      G ≠ Tree.empty ∧ Drops q s (q+2) (shift q 1 G) (PhysBT.body (q+1) L.tail) ∧
      (PhysBT.body (q+1) L.tail).cols = L.tail ∧ R = G.cols

theorem push_unique {U : Stack} (a : Push q b T A) (d : Push q b T U) : A = U := by
  have h := a.2;have e := d.2
  cases g : pureTop q b (forest T) <;> rw [g] at h e
  · exact h.trans e.symm
  obtain ⟨_,_,V,v,rfl⟩ := h;obtain ⟨_,_,W,w,rfl⟩ := e
  rw [(drop_unique _ _ _ _).unique v w]

theorem pop_unique {U : Stack} (a : Pop q b T A) (d : Pop q b T U) : A = U := by
  have h := a.2;have e := d.2
  cases g : pureTop q b (forest T) <;> rw [g] at h e
  · exact h.trans e.symm
  exact h.2.2.2.2.2.trans e.2.2.2.2.2.symm

theorem push_step (h : q ≤ k) :
    Push q (base q) [row q k true] [cap q,row (q+1) k true] := by
  refine ⟨base_mark q,?_⟩;rw [insert_gate h]
  exact ⟨by simp,top_end h,_,trial _ _ _,by rw [cap_head];rfl⟩

theorem pop_step (h : q ≤ k) :
    Pop q (base q) [cap q,row (q+1) k true] [row q k true] := by
  refine ⟨base_mark q,?_⟩;rw [again]
  simp only [stop_cap le_rfl,cap_head,List.head?_cons,List.tail_cons,high_again h,body_end_row]
  rw [← shifted,project_shift,shifted]
  have a := trial q k (ds (q+1))
  rw [shifted] at a
  simp [a,forest,Tree.empty,Tree.cols]

end R5ZFullTowerBT
