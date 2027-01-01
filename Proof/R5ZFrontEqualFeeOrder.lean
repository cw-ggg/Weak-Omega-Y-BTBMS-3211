import R5ZFrontEqualFeeNative
import R5ZFrontEqualFee
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
namespace R5ZFrontEqualFee.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
open R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistEntry
open R5Z.HistStart.Bare (bar fee)
open R5ZStableManyBT R5ZStableProtectBT
variable {x n k m : ℕ} {A R T : Stack} {b : Column} {D E : Forest} {s : List Key} {L : List Patch}
open R5ZFrontOrdinaryOrder (root_lt enc_lt cons_lt)
open R5ZSelfPacketBT (readBT readBT_spec writeBT ReadBT)
open R5ZStableInflate (BTree)
open R5ZTipOrder (Same ordinary forestLT)
variable {r s : List BTree}

theorem bar_lt (x : ℕ) : tokens (bar x k) < tokens (bar x m) ↔ k < m := by
  induction k generalizing m with
  | zero => cases m <;> simp [tokens,bar,List.replicate_succ]
  | succ k ih =>
    cases m with
    | zero => simp [tokens,bar]
    | succ m =>
      simp only [bar,List.replicate_succ,tokens,List.map_cons,List.cons_lt_cons_iff,
        lt_self_iff_false,false_or,true_and,Nat.succ_lt_succ_iff]
      exact ih

theorem head_lt : head k < head m ↔ k < m := by
  change R5ZStableBT.encodeHead (forest [[],leaf 0,bar 0 (k+3)]) <
    R5ZStableBT.encodeHead (forest [[],leaf 0,bar 0 (m+3)]) ↔ _
  rw [enc_lt,root_lt,cons_lt,bar_lt];simp

theorem blocks_lt (a : Blocks x n k R) (b : Blocks x n m T) : forest R < forest T ↔ k < m := by
  induction k generalizing x n m R T with
  | zero =>
    rw [blocks_zero.mp a]
    cases m with
    | zero => rw [blocks_zero.mp b];simp
    | succ m => obtain ⟨_,rfl,_⟩ := blocks_step.mp b;simp [forest,board_lt,board]
  | succ k ih =>
    obtain ⟨_,rfl,a0⟩ := blocks_step.mp a
    cases m with
    | zero => rw [blocks_zero.mp b];simp [forest,board_lt,board]
    | succ m =>
      obtain ⟨_,rfl,b0⟩ := blocks_step.mp b
      rw [root_lt,root_lt,ih a0 b0,Nat.succ_lt_succ_iff]

theorem table_lt (a : Blocks 0 0 (k+1) R) (b : Blocks 0 0 (m+1) T) :
    table R < table T ↔ k < m := by
  rw [table,table,root_lt,blocks_lt a b,Nat.succ_lt_succ_iff]

/-- 同一首叶。原件首差在裸串长度，改表后在多出的第一整块。 -/
theorem same (a : Blocks 0 0 (k+1) R) (b : Blocks 0 0 (m+1) T) :
    Same (· < ·) (· < ·) (head k) (head m) (table R) (table T) :=
  Same.linear (head_lt.trans (table_lt a b).symm) (head_lt.trans (table_lt b a).symm)

theorem packets (a : Blocks 0 0 (k+1) R) (b : Blocks 0 0 (m+1) T)
    (rd : readBT (table R) = some r) (sd : readBT (table T) = some s) :
    Same (· < ·) (forestLT ordinary) (head k) (head m) r s := by
  have t := same a b
  have u := R5ZFrontOrdinaryOrder.read (readBT_spec.mp rd) (readBT_spec.mp sd)
  exact ⟨t.1.trans u.1,t.2.trans u.2⟩

theorem candidate {f : ℕ} (a : Blocks 0 0 (k+1) R) (b : Blocks 0 0 (m+1) T)
    (img : ∃ L, ReadBT L r) (wr : writeBT f r = some (table R)) (rd : readBT (table T) = some s) :
    Same (· < ·) (forestLT ordinary) (head k) (head m) r s :=
  packets a b ((R5ZSelfPacketBT.inverse img).mp wr).1 rd

theorem family (k : ℕ) : ∃ R L r, Blocks 0 0 (k+1) R ∧ Result (head k) (table R) ∧
    execute [] [] (forest R) = some L ∧ L.length = k ∧ (∀ t ∈ L, t.kept = [leaf 0]) ∧
    readBT (table R) = some r ∧ (∀ f, writeBT f r = some (table R) ↔ 2*(k+1) ≤ f) ∧
    R5ZZoneBTRun.RealHead (head k) ∧ R5ZStableBT.stable (head k) = true ∧
    R5ZRenameBT.FiniteLeaves (head k) := by
  obtain ⟨R,L,h,_,g,_,l,t,_⟩ := nonbare k
  obtain ⟨r,d,w⟩ := both h
  exact ⟨R,L,r,h,result h,g,l,fun a v => (t a v).1,d,w,real k,stable_head k,finite k⟩

end R5ZFrontEqualFee.History
