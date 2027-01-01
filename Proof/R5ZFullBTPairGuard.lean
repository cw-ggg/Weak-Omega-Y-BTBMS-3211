import R5ZFullBTPairMenu
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFullBTPair
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT
open R5ZStableInflate (BTree BPacket RootTop)
open R5ZStableCrownBT

theorem first_charge (k : ℕ) : charge 0 (priceRow 1 (firstRow k)) = short k := by
  rw [first_key];exact nu_of_noninc (small_ok 0 k).1

theorem root_stop (k : ℕ) (p : Bool) : top 0 (full k p) [firstRow k,row 1 k p] = [] := by
  have t : test 0 (full k p) 1 (firstRow k) = false := by
    rw [← Bool.not_eq_true,test_spec,TestHigh,first_charge]
    change ¬ ((∃ u, some 0 = some u ∧ 0 < u) ∨ full k p < short k)
    simp [(over k p).not_gt]
  simp [top,spanHigh,t]

theorem root_guard (k : ℕ) (p : Bool) : GuardSkip [] [] (forest [firstRow k,row 1 k p]) := by
  intro s m;rw [List.length_nil,root_menu] at m
  rcases List.mem_cons.mp m with rfl|m
  · have off : ¬ Allowed 0 [] (forest [firstRow k,row 1 k p]) (short k) := by
      intro a;apply a.2 _ (again _ _);simp [rest,priceRow]
    exact ⟨fun y => (off y).elim,.skip (fun y => off y.1)⟩
  rw [List.mem_singleton.mp m]
  refine ⟨fun _ => root_stop k p,.skip ?_⟩
  rintro ⟨_,e⟩
  change (bottom 0 (full k p) [firstRow k,row 1 k p]).head? = some _ at e
  simp only [bottom,Tree.cols,List.length_nil,root_stop] at e
  have same : firstRow k = History.crown 0 [] (full k p) [] := Option.some.inj e
  have bad := root_price (big_ok 0 k p) []
  rw [←same] at bad
  change priceRow 1 (firstRow k) = _ at bad
  rw [first_key] at bad;simp [bill,full] at bad

theorem inner_stop (k : ℕ) (p : Bool) : top 1 (full k p) [row 1 k p] = [] := by
  have t : test 1 (full k p) 2 (row 1 k p) = false := by
    rw [← Bool.not_eq_true,test_spec,TestHigh,billed 1 k p]
    change ¬ ((∃ u, some 1 = some u ∧ 1 < u) ∨ full k p < full k p)
    simp
  simp [top,spanHigh,t]

theorem no_second (k : ℕ) (p : Bool) : pureTop 1 (firstRow k) (forest [row 1 k p]) = none := by
  have g : amount (priceRow 1 (firstRow k)) = short k := first_charge k
  have notPure : positivePure (I p) = false := by cases p <;> decide +kernel
  have e : PhysBT.parent (priceRow (1+1) (row 1 k p)) 0 = some 1 := rfl
  rw [pureTop,first_mark]
  simp only [Tree.cols,List.head?_cons,Option.bind_some,e,show (firstRow k).isEmpty = false from rfl,
    Bool.false_eq_true,↓reduceIte,g,billed,over,guard,Option.bind_eq_bind,Option.pure_def]
  simp [short,full,notPure]

theorem end_cursor (k : ℕ) (L : List Key) : BT.pos (priceRow 1 (firstRow k)) (D k :: L) = 1 := by
  rw [first_key];change cursor [D k] _ = _
  rw [cursor.eq_3,if_neg (lt_irrefl _),if_pos rfl,cursor.eq_1]

theorem hit_short (k : ℕ) : port (priceRow 1 (firstRow k)) (short k) = false := by
  rw [port,if_pos];rw [hit,end_cursor,first_key];exact nu_of_noninc (small_ok 0 k).1

theorem open_long (k : ℕ) (p : Bool) : Allowed 1 (firstRow k) (forest [row 1 k p]) (full k p) := by
  refine ⟨?_,fun _ => by rw [no_second];simp⟩
  rw [port,if_neg]
  · rw [BT.g,rest,end_cursor];rfl
  rw [hit,end_cursor,first_key]
  change nu (short k) ≠ full k p
  rw [nu_of_noninc (small_ok 0 k).1];exact (over k p).ne

theorem match_long (k : ℕ) (p : Bool) : History.crown 1 (firstRow k) (full k p) [] = row 1 k p := by
  apply (price_eq (1+1) _ _).mp
  rw [row_key,History.crown,List.length_nil,Nat.add_zero,head_relative (by decide) _ (big_ok 1 k p).2.2,
    reply,rest,end_cursor];rfl

theorem inner_guard (k : ℕ) (p : Bool) : GuardSkip [[]] (firstRow k) (forest [row 1 k p]) := by
  intro s m;rw [List.length_singleton,inner_menu] at m
  rcases List.mem_cons.mp m with rfl|m
  · have off : ¬ Allowed 1 (firstRow k) (forest [row 1 k p]) (short k) :=
      fun a => Bool.false_ne_true ((hit_short k).symm.trans a.1)
    exact ⟨fun y => (off y).elim,.skip (fun y => off y.1)⟩
  rw [List.mem_singleton.mp m]
  refine ⟨fun _ => inner_stop k p,.flat (P:=[]) (R:=[]) (V:=Tree.empty) (G:=Tree.empty) ?_ ?_ le_rfl⟩
  · refine ⟨open_long k p,(inner_stop k p).symm,?_,rfl⟩
    rw [bottom,List.length_singleton,Tree.cols,inner_stop,match_long];rfl
  change Closes _ (project 1 (shift 1 1 Tree.empty)) Tree.empty
  rw [project_shift];exact .empty

theorem low_first (k : ℕ) : lowGate (priceRow 1 (firstRow k)) (priceRow 0 []) = none := by
  rw [first_key,lowGate,if_neg (d_pos k).ne']
  change lowDecision [] 0 (short k) false = _
  rw [lowDecision,drop_early (small_ok 0 k).2.2 le_rfl]
  change (if D k = pureFee (degree (D k)) then none else _) = _
  rw [d_deg,if_pos rfl]

theorem low_last (k : ℕ) (p : Bool) : lowGate (priceRow 2 (row 1 k p)) (priceRow 1 (firstRow k)) =
    if p then some false else none := by
  rw [row_key 1 k p,lowGate,if_neg (d_pos k).ne']
  change lowDecision _ 1 (full k p) false = _
  rw [lowDecision,drop_early (big_ok 1 k p).2.2 le_rfl]
  have g : grade (priceRow 1 (firstRow k)) = short k := first_charge k
  simp only [firstDue,first_mark,Option.map_none,reduceCtorEq,↓reduceIte,g,over]
  cases p
  · rfl
  change (if I true = pureFee (degree (I true)) then none else _) = _
  rw [if_neg (by decide +kernel)];rfl
end R5ZFullBTPair
