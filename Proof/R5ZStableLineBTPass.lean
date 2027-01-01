import R5ZStableLineBTGuard
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZStableLineBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT
open R5ZStableInflate (BTree BPacket RootTop)
open R5ZStableCrownBT
open R5TriProbe (L)

theorem attached (k : ℕ) (A : Stack) (l : 1 < A.length) : Quiet A (height 1 k).cols := by
  induction k generalizing A with
  | zero =>
    change Quiet A [bar 1 1]
    refine .cons (unmarked _ _ _) ?_ (guard_end _ _) (.inr ⟨1,Tree.empty,_,rfl,.inl rfl⟩) ?_ .nil
    · simp [pureTop,unmarked,Tree.cols]
    intro e m;rw [(List.mem_replicate.mp m).2];exact .nil
  | succ k ih =>
    rw [height,Tree.cols,List.replicate_succ,List.cons_append]
    change Quiet A (bar 1 2 :: (height 1 k).cols)
    have hd : ∃ c, (height 1 k).cols.head? = some c ∧
        PhysBT.parent (priceRow (A.length+1) c) 0 = some 1 ∧ PhysBT.below A.length c = false := by
      cases k with
      | zero => exact ⟨_,rfl,rfl,decide_eq_false l.not_ge⟩
      | succ n => rw [height,Tree.cols,List.replicate_succ,List.cons_append];exact ⟨_,rfl,rfl,decide_eq_false l.not_ge⟩
    obtain ⟨c,g,p,b⟩ := hd
    obtain ⟨T,e⟩ := List.head?_eq_some_iff.mp g
    refine .cons (unmarked _ _ _) ?_ ?_ (.inr ⟨1,Tree.empty,_,rfl,.inl rfl⟩) ?_ (ih _ (by simp;omega))
    · rw [e];simp [pureTop,unmarked,Tree.cols,p,l.ne,guard]
    · have empty : PhysBT.body A.length (height 1 k).cols = PhysBT.body A.length [] := by
        rw [e,PhysBT.body,List.takeWhile_cons,if_neg (by simp [b])];rfl
      rw [empty];exact guard_end _ _
    intro e m;rw [(List.mem_replicate.mp m).2];exact .nil

/-- 空根后只有最后一列。正向 wrap 在空的 high 停，逆向无下一列且不强制。
    低接暂存的父列始终为空，附件使用前两列构成的栈。 -/
def LastVisit (c : Column) : Prop := Public [[],c] 1 ∧
  mark (priceRow 1 c) = none ∧ pureTop 1 c Tree.empty = none ∧
  GuardSkip [[]] c (PhysBT.body 1 []) ∧ lowGate (priceRow 1 c) (priceRow 0 []) = some false ∧
  top 1 [Tree.empty] [] = [] ∧ (∀ e ∈ c, Quiet [[],c] e.2.cols)

theorem visit (k : ℕ) : LastVisit (cell k) := by
  refine ⟨first k,unmarked_cell k,?_,guard_end _ _,low k,rfl,?_⟩
  · simp [pureTop,Tree.empty,Tree.cols,unmarked_cell]
  intro e m;rw [List.mem_singleton.mp m];exact attached k _ (by simp)

/-- 单列非强制分支。根的保护正向按 Descend 计算，反向按 execute 计算。 -/
def Inflate (E J : Forest) : Prop := RootTop E J ∧ ∃ c,
  J = forest [[],c] ∧ LastVisit c ∧ PhysBT.body 0 [c] = forest [c] ∧
  Descend (forest [c]) (menu 0 (forest [c])) (forest [c]) ∧ LowSkip 0 []

def Deflate (J E : Forest) : Prop := (∃ c,
  J = forest [[],c] ∧ LowSkip 0 [] ∧ execute [] [] (PhysBT.body 0 [c]) = some [] ∧
  LastVisit c) ∧ UndoRoot J E

theorem passes (k : ℕ) : Inflate (L k) (L k) ∧ Deflate (L k) (L k) := by
  have t : pureTop 0 [] (forest (L k).cols.tail) = none := gate k
  exact ⟨⟨⟨rfl,rfl,by rw [t]⟩,cell k,rfl,visit k,rfl,descend k,.inl rfl⟩,
    ⟨⟨cell k,rfl,.inl rfl,(root_guard k).run,visit k⟩,rfl,rfl,by rw [t]⟩⟩

theorem inflate_iff (k : ℕ) (J : Forest) : Inflate (decodeHead (head k)) J ↔ J = L k := by
  have ok : Inflate (decodeHead (head k)) (L k) := by rw [decoded];exact (passes k).1
  exact ⟨fun i => (R5ZStableInflate.first_apply (real k) (stable_head k) (finite k)).unique i.1 ok.1,
    by rintro rfl;exact ok⟩

theorem deflate_iff (k : ℕ) (E : Forest) : Deflate (L k) E ↔ E = L k :=
  ⟨fun i => undo_unique i.2 (passes k).2.2,by rintro rfl;exact (passes k).2⟩

end R5ZStableLineBT
