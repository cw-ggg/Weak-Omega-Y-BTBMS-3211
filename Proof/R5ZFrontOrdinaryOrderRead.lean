import R5ZFrontOrdinaryOrderSplit
/-! 首差进入后体时重建共同祖先栈。离开后体时必须先耗完同一段，才递入同胞。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZFrontOrdinaryOrder
open BTBMS R5Z.Phys
open R5Z.PhysBT (Stack forest)
open R5ZStableInflate (BTree)
open R5ZTipOrder (Same First ordinary trees charges forestLT lex_cons)
open R5ZSelfPacketBT (Reads ReadBT readBT writeBT readBT_spec inverse)
variable {u z : ℕ} {path : List ℕ} {R T : Stack} {h k : List BTree}

theorem board_eq : board R = board T ↔ R = T := (List.map_injective_iff.mpr tokens_inj).eq_iff

theorem read_eq (a : Reads z u path R h) (b : Reads z u path T k) :
    board R = board T ↔ h = k := by
  rw [board_eq]
  constructor
  · rintro rfl;exact a.unique b
  rintro rfl;exact a.write.unique b.write

theorem read_lt (a : Reads z u path R h) (b : Reads z u path T k)
    (s : path.Pairwise (· < ·)) (m : ∀ x ∈ path, x ≤ u) (lt : u < z) :
    board R < board T ↔ forestLT ordinary h k := by
  induction a generalizing T k with
  | nil => cases b <;> simp [board,forestLT]
  | @node z u p i path c x W A S r h l a mp ip run pay body tail left low right down rest =>
    subst i
    cases b with
    | nil => simp [board,forestLT]
    | @node _ _ q j _ d y V B T t k f b mq jq run' pay' body' tail' left' low' right' =>
      subst j;subst W;subst V
      obtain ⟨cl,ce⟩ := row s mp mq m a run pay b run' pay'
      change tokens c :: board (A ++ S) < tokens d :: board (B ++ T) ↔ List.Lex (trees ordinary) _ _
      rw [List.cons_lt_cons_iff,cl,ce,splitBody lt body body' right right',lex_cons,First,First,First,
        charged_lt low low',charged_eq]
      by_cases eq : p = q
      · subst q
        have ord : ((path.take (path.idxOf p+1)) ++ [z]).Pairwise (· < ·) := by
          refine List.pairwise_append.mpr ⟨s.take,by simp,?_⟩
          intro v i w j;rw [List.mem_singleton.mp j];exact (m _ (List.mem_of_mem_take i)).trans_lt lt
        have lim : ∀ x ∈ path.take (path.idxOf p+1) ++ [z], x ≤ z := by
          intro v i
          rcases List.mem_append.mp i with t|t
          · exact (m _ (List.mem_of_mem_take t)).trans lt.le
          exact le_of_eq (List.mem_singleton.mp t)
        have dl := down left' ord lim (Nat.lt_succ_self _)
        have de := read_eq left left'
        have tail_eq : board A = board B → (board S < board T ↔ forestLT ordinary l f) := by
          intro e;obtain rfl := board_eq.mp e
          exact rest right' s m (by omega)
        simp only [First,lt_self_iff_false,true_and,false_or]
        rw [dl,←de];tauto
      have neq := mt (positions s mp mq).2.mpr eq
      simp only [First,neq,false_and,or_false]

variable {J K : Forest}

theorem read (a : ReadBT J h) (b : ReadBT K k) :
    Same (· < ·) (forestLT ordinary) J K h k := by
  obtain ⟨R,rfl,x,_⟩ := a;obtain ⟨T,rfl,y,_⟩ := b
  constructor
  · dsimp only;rw [forest,forest,board_lt]
    change tokens [] :: board R < tokens [] :: board T ↔ _
    simp only [List.cons_lt_cons_iff,lt_self_iff_false,true_and,false_or]
    exact read_lt x y (by simp) (by simp) (by decide)
  rw [forest,forest,Tree.node.injEq,List.cons.injEq,eq_self,true_and,←board_eq]
  exact read_eq x y

/-- 写图本身可有空收费，故写侧还需像条件。不要求许可、标准性或反读等式。 -/
theorem write_read {n : ℕ} (img : ∃ L, ReadBT L h) (a : writeBT n h = some J)
    (b : readBT K = some k) : Same (· < ·) (forestLT ordinary) J K h k :=
  read (readBT_spec.mp ((inverse img).mp a).1) (readBT_spec.mp b)
end R5ZFrontOrdinaryOrder
