import R5ZFullBTPairGuard
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFullBTPair
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT
open R5ZStableInflate (BTree BPacket RootTop)
open R5ZStableCrownBT

/-- 附件各列最多两裸，验证即使检查全部门也不会写入。 -/
theorem attached (A : Stack) (z n : ℕ) (l : z < A.length) : Quiet A (List.replicate n (bar z 2)) := by
  induction n generalizing A with
  | zero => exact .nil
  | succ n ih =>
    cases n with
    | zero => exact quiet_two A z
    | succ n =>
      rw [List.replicate_succ]
      refine .cons (unmarked _ _ _) ?_ ?_ (.inr ⟨z,Tree.empty,_,rfl,.inl rfl⟩) ?_ (ih _ (by simp;omega))
      · have r : PhysBT.parent (priceRow (A.length+1) (bar z 2)) 0 = some z := rfl
        rw [List.replicate_succ];simp [pureTop,unmarked,Tree.cols,r,l.ne,guard]
      · have b : PhysBT.below A.length (bar z 2) = false := decide_eq_false l.not_ge
        have e : PhysBT.body A.length (List.replicate (n+1) (bar z 2)) = PhysBT.body A.length [] := by
          rw [List.replicate_succ,PhysBT.body,List.takeWhile_cons,if_neg (by simp [b])];rfl
        rw [e];exact guard_end _ _
      intro e m;rw [(List.mem_replicate.mp m).2];exact .nil

theorem attached_last (A : Stack) (p : Bool) : Quiet A (lastH 2 p).cols := by
  cases p
  · exact .nil
  change Quiet A [bar 2 1]
  refine .cons (unmarked _ _ _) ?_ (guard_end _ _) (.inr ⟨2,Tree.empty,_,rfl,.inl rfl⟩) ?_ .nil
  · simp [pureTop,unmarked,Tree.cols]
  intro e m;rw [(List.mem_replicate.mp m).2];exact .nil

/-- 保护遍逐键开门时只走空高段。逆遍以同一表调用 execute。 -/
def Visits (J : Forest) : Prop := ∃ a b, J = forest [[],a,b] ∧
  Public [[],a,b] 1 ∧ Public [[],a,b] 2 ∧
  mark (priceRow 1 a) = none ∧ pureTop 1 a (forest [b]) = none ∧
  mark (priceRow 2 b) = none ∧ pureTop 2 b Tree.empty = none ∧
  (∀ e ∈ a, Quiet [[],a] e.2.cols) ∧ (∀ e ∈ b, Quiet [[],a,b] e.2.cols) ∧
  GuardSkip [[],a] b (PhysBT.body 2 []) ∧ GuardSkip [[]] a (PhysBT.body 1 [b]) ∧
  GuardSkip [] [] (PhysBT.body 0 [a,b]) ∧ LowSkip 0 [] ∧
  lowGate (priceRow 1 a) (priceRow 0 []) = none ∧
  (lowGate (priceRow 2 b) (priceRow 1 a) = none ∨
    lowGate (priceRow 2 b) (priceRow 1 a) = some false ∧ top 2 [Tree.empty] [] = [])

theorem visit (k : ℕ) (p : Bool) : Visits (table k p) := by
  have a : Public [[],firstRow k,row 1 k p] 1 := .next (by decide : 0 < 1)
    (R5ZStableInflate.send_at 1 0 [] (by simp) (by simp) (pureH 1 k) [] (.inr (pos _ _))) .stop
  have b : Public [[],firstRow k,row 1 k p] 2 := .next (by decide : 1 < 2)
    (R5ZStableInflate.send_at 2 1 [] (by simp) (by simp) (pureH 2 k) [(1,lastH 2 p)] (.inr (pos _ _))) a
  refine ⟨_,_,rfl,a,b,first_mark k,no_second k p,row_mark 1 k p,?_,?_,?_,guard_end _ _,
    inner_guard k p,root_guard k p,.inl rfl,low_first k,?_⟩
  · simp [pureTop,Tree.empty,Tree.cols,row_mark 1 k p]
  · intro e m;rw [List.mem_singleton.mp m];exact attached _ _ _ (by simp)
  · intro e m;rcases List.mem_cons.mp m with rfl|m
    · exact attached _ _ _ (by simp)
    rw [List.mem_singleton.mp m];exact attached_last _ _
  rw [low_last];cases p <;> simp [top,spanHigh]

def Inflate (E J : Forest) := RootTop E J ∧ Visits J

def Deflate (J E : Forest) := Visits J ∧
  execute [] [] (PhysBT.body 0 J.cols.tail) = some [] ∧
  execute [[]] (J.cols[1]?.getD []) (PhysBT.body 1 (J.cols.drop 2)) = some [] ∧ UndoRoot J E

theorem passes (k : ℕ) (p : Bool) : Inflate (original k p) (table k p) ∧
    Deflate (table k p) (original k p) :=
  ⟨⟨first_apply k p,visit k p⟩,visit k p,(root_guard k p).run,(inner_guard k p).run,undo k p⟩

theorem inflate_iff (k : ℕ) (p : Bool) (J : Forest) : Inflate (decodeHead (head k p)) J ↔ J = table k p := by
  have ok : Inflate (decodeHead (head k p)) (table k p) := by rw [decoded];exact (passes k p).1
  exact ⟨fun i => (R5ZStableInflate.first_apply (real k p) (stable_head k p) (finite k p)).unique i.1 ok.1,
    by rintro rfl;exact ok⟩

theorem deflate_iff (k : ℕ) (p : Bool) (E : Forest) : Deflate (table k p) E ↔ E = original k p :=
  ⟨fun i => undo_unique i.2.2.2 (undo k p),by rintro rfl;exact (passes k p).2⟩
end R5ZFullBTPair
