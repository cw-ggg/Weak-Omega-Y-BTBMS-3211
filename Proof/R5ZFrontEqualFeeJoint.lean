import R5ZFrontEqualFeeCandidate
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZFrontEqualFee
open BTBMS R5Z.Phys R5Z.PhysBT
open R5Z.HistEntry (Blocks blocks_step existsBlocks)
open R5Z.HistStart.Bare (bar)
open R5ZStableInflate (BTree)
open R5ZSelfPacketBT (ReadBT readBT writeBT)
open R5ZSelfPassBT (inflateHead deflateHead)
open R5ZStableBT (decodeHead encodeHead)
open R5ZStableProtectBT (Inflate)
open R5ZTipOrder (Same ordinary forestLT)
open R5ZFrontOrdinaryOrder (root_lt enc_lt cons_lt layout original start write_read)
open R5ZFullBTPair (pureH firstRow)
variable {X Y J K : Forest} {r s : List BTree} {fuel i k : ℕ} {R : Stack}

theorem below_pure (k : ℕ) : forest [bar 1 1] < pureH 1 k := by
  delta pureH
  rw [List.replicate_succ]
  exact cons_lt.mpr (.inl (History.bar_lt 1 |>.mpr (by decide)))

theorem separated (h : Blocks 0 0 (k+1) R) (u : inflateHead X = some J) :
    History.head k < X ∧ History.table R < J := by
  obtain ⟨_,e,p⟩ := R5ZSelfPassBT.head_in.mp u
  obtain ⟨⟨i,v,t⟩,_⟩ := shape p
  rw [t] at p e
  obtain ⟨c,_,rfl⟩ := layout p
  obtain ⟨_,rfl,_⟩ := blocks_step.mp h
  have d : ∀ a : Column, tokens (History.leaf 0) < tokens (start i a) :=
    fun _ => List.Lex.rel (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,below_pure i⟩))
  constructor
  · rw [← e]
    change encodeHead (forest [[],History.leaf 0,bar 0 (k+3)]) < _
    rw [original,enc_lt];exact cons_lt.mpr (.inl (d v))
  rw [History.table,root_lt];exact cons_lt.mpr (.inl (d []))

/-- 单链正反检查，或任一长日志原件上的三遍关系。不指定输出列的形状。 -/
def Branch (X J : Forest) : Prop := inflateHead X = some J ∨
  (∃ k, X = History.head k) ∧ Inflate (decodeHead X) J

theorem history_table (u : Inflate (decodeHead (History.head k)) J) :
    ∃ R, Blocks 0 0 (k+1) R ∧ J = History.table R := by
  obtain ⟨R,b⟩ := existsBlocks 0 0 (k+1)
  exact ⟨R,b,((History.result b).1 J).mp u⟩

theorem joint (a : Branch X J) (b : Branch Y K) : Same (· < ·) (· < ·) X Y J K := by
  rcases a with a|⟨⟨k,rfl⟩,a⟩
  · rcases b with b|⟨⟨m,rfl⟩,b⟩
    · exact heads (R5ZSelfPassBT.inverse_head.mp a) b
    obtain ⟨_,h,rfl⟩ := history_table b
    obtain ⟨p,q⟩ := separated h a
    exact Same.linear (iff_of_false p.not_gt q.not_gt) (iff_of_true p q)
  obtain ⟨_,h,rfl⟩ := history_table a
  rcases b with b|⟨⟨m,rfl⟩,b⟩
  · obtain ⟨p,q⟩ := separated h b
    exact Same.linear (iff_of_true p q) (iff_of_false p.not_gt q.not_gt)
  obtain ⟨_,g,rfl⟩ := history_table b
  exact History.same h g

theorem joint_packets (a : Branch X J) (b : Branch Y K)
    (img : ∃ L, ReadBT L r) (wr : writeBT fuel r = some J) (rd : readBT K = some s) :
    Same (· < ·) (forestLT ordinary) X Y r s := by
  have p := joint a b
  have q := write_read img wr rd
  exact ⟨p.1.trans q.1,p.2.trans q.2⟩

theorem from_candidate (img : ∃ L, ReadBT L r) (wr : (writeBT fuel r).bind deflateHead = some X)
    (b : Branch Y K) (rd : readBT K = some s) : Same (· < ·) (forestLT ordinary) X Y r s := by
  obtain ⟨_,w,x⟩ := Option.bind_eq_some_iff.mp wr
  exact joint_packets (.inl (R5ZSelfPassBT.inverse_head.mpr x)) b img w rd

end R5ZFrontEqualFee
