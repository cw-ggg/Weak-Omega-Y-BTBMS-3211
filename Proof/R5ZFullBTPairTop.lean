import R5ZFullBTPairPrice
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFullBTPair
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT
open R5ZStableInflate (BTree BPacket RootTop)
open R5ZStableCrownBT

theorem gate (k : ℕ) (p : Bool) : pureTop 0 [] (forest [row 0 k p]) = some (short k) := by
  rw [R5ZStableInflate.pure_first (order 0 k p) (pos _ _),pure_key,if_pos (is_pure k)]

theorem again (k : ℕ) (T : Stack) : pureTop 0 [] (forest (firstRow k::T)) = some (short k) := by
  rw [firstRow,R5ZStableInflate.pure_first (List.pairwise_singleton _ _) (pos _ _),pure_key,if_pos (is_pure k)]

theorem over (k : ℕ) (p : Bool) : short k < full k p := List.Lex.cons List.Lex.nil

theorem all_high (x k : ℕ) (p : Bool) : top x (short k) [row x k p] = [row x k p] := by
  have t : test x (short k) (x+1) (row x k p) = true := by
    rw [test_spec];right;rw [billed];exact over k p
  simp [top,spanHigh,t]

theorem lead (k : ℕ) : firstRow k = headColumn 0 1 [] (short k) := by
  apply (price_eq 1 _ _).mp
  rw [first_key];exact congrArg tokens (root_price (small_ok 0 k) []).symm

theorem shifted (k : ℕ) (p : Bool) : shift 0 1 (forest [row 0 k p]) = forest [row 1 k p] := by
  cases p <;> simp only [shift,Tree.map,treeMapCols_eq_map,treeMapCol_eq_map,row,lastH,List.map_replicate,
    List.map_cons,List.map_nil] <;> rfl

theorem no_inner {k : ℕ} {p : Bool} {V : Forest} : ¬ Nudge 0 (short k) 3 (lastH 2 p) V := by
  intro t
  obtain ⟨B,a,b,g,_⟩ := t.layout 0
  cases p
  · simp [lastH,gwordAt,gwordCols,Tree.empty] at g
  change [_] = B ++ [_] at g
  obtain ⟨_,u⟩ := List.append_singleton_inj.mp (show [] ++ [_] = _ from g)
  have v := congrArg BT.parent u
  change (↑(2:ℕ) : WithBot ℕ) = WithBot.map (shiftVal 0 1) (BT.parent a) at v
  rw [b] at v;exact (by decide : (↑(2:ℕ) : WithBot ℕ) ≠ ↑(1:ℕ)) v

theorem trial (k : ℕ) (p : Bool) : Drops 0 (short k) 2 (shift 0 1 (forest [row 0 k p]))
    (forest [row 1 k p]) := by
  rw [shifted]
  refine .inr ⟨?_,rfl⟩
  rintro ⟨V,v⟩
  generalize e : forest [row 1 k p] = A at v
  cases v with
  | bare b =>
    unfold lastBit at e
    obtain ⟨rfl,y⟩ := List.append_singleton_inj.mp (show [] ++ [row 1 k p] = _ from Tree.node.inj e)
    rw [← y] at b
    apply (over k p).not_ge
    change amount (priceRow (1+1) (row 1 k p)) ≤ _ at b
    rw [row_key] at b
    change nu (full k p) ≤ _ at b
    rw [nu_of_noninc (sorted k p)] at b;exact b
  | inner t =>
    unfold lastBit at e
    obtain ⟨rfl,y⟩ := List.append_singleton_inj.mp (show [] ++ [row 1 k p] = _ from Tree.node.inj e)
    change [(1,pureH 2 k)] ++ [(1,lastH 2 p)] = _ at y
    obtain ⟨_,w⟩ := List.append_singleton_inj.mp y
    obtain ⟨_,rfl⟩ := Prod.mk.inj w
    exact no_inner t

theorem first_apply (k : ℕ) (p : Bool) : RootTop (original k p) (table k p) := by
  exact (R5ZStableInflate.Pure.undo_full (gate k p) (all_high 0 k p) (by simp) (lead k)
    (trial k p) (again k _) (by rw [lead];exact stop_root (small_ok 0 k) _) (all_high 1 k p)).1

theorem undo (k : ℕ) (p : Bool) : UndoRoot (table k p) (original k p) := by
  have h := first_apply k p
  rw [←decoded] at h ⊢
  exact (root_back (real k p) (stable_head k p) (finite k p) h).1
end R5ZFullBTPair
