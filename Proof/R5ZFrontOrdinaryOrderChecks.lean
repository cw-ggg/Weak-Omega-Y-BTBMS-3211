import R5ZFrontOrdinaryOrder
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
namespace R5ZFrontOrdinaryOrder.Checks
open BTBMS (Forest)
open R5ZFrontOrdinaryOrder.Family
open R5ZStableBT (encodeHead)
open R5ZSelfPassBT (inflate deflate inflateHead deflateHead)
open R5ZSelfPacketBT (readBT writeBT readBT_spec)
open R5ZTipOrder (Same forestLT ordinary)

theorem history : Source (transfer 2) (encodeHead (base 0 0)) (trees 0 0) := by
  refine archived (i:=0) (u:=[(0,extra 1 0),(0,BTBMS.Tree.empty)]) (J:=table 0 0)
    R5ZSelfPassBT.reverse_guard ?_ rfl rfl R5ZSelfPassBT.paid_high R5ZSelfPassBT.low_run
    (read_table le_rfl)
  change R5Z.BT.history _ [(R5ZSelfPassBT.logStep.fee,R5ZSelfPassBT.logStep.result 1)] _ = _
  rw [R5Z.History.history_take _ _ _ le_rfl]
  rfl

theorem first_fee : Same (· < ·) (forestLT ordinary) (encodeHead (base 0 0))
    (encodeHead (base 1 0)) (trees 0 0) (trees 1 0) :=
  dst history (source (Nat.zero_le 1))

/-- 保护履历与完整正反物理关系，取自原生转交例。 -/
theorem first : R5ZStableProtectBT.Result (encodeHead (base 0 0)) (table 0 0) ∧
    R5Z.HistRun.execute [[]] R5ZSelfPassBT.cap R5ZSelfPassBT.splitBody = some [R5ZSelfPassBT.logStep] ∧
    Match (encodeHead (base 0 0)) (encodeHead (base 0 0)) (trees 0 0) (trees 0 0) :=
  ⟨R5ZSelfPassBT.physical,R5ZSelfPassBT.reverse_guard,_,history,source le_rfl⟩

theorem shallow : inflate (base 1 0) = some (table 1 0) := R5ZSelfPassBT.second_degree

theorem deep : inflate (base 1 1) = some (table 1 1) := by decide +kernel

theorem computed : (inflateHead (encodeHead (base 1 1))).bind readBT = some (trees 1 1) ∧
    (writeBT 4 (trees 1 0)).bind deflateHead = some (encodeHead (base 1 0)) := by
  have a : inflateHead (encodeHead (base 1 1)) = some (table 1 1) := by
    rw [R5ZSelfPassBT.head_in];exact ⟨by decide +kernel,rfl,deep⟩
  have b : deflateHead (table 1 0) = some (encodeHead (base 1 0)) := by
    rw [←R5ZSelfPassBT.inverse_head,R5ZSelfPassBT.head_in];exact ⟨by decide +kernel,rfl,shallow⟩
  rw [a,Option.bind_some,write_table (Nat.zero_le 1),Option.bind_some,b]
  exact ⟨readBT_spec.mpr (read_table le_rfl),rfl⟩

theorem second_fee : Same (· < ·) (forestLT ordinary)
    (encodeHead (base 1 0)) (encodeHead (base 1 1)) (trees 1 0) (trees 1 1) :=
  physical (i:=1) (j:=1) ⟨_,read_table (Nat.zero_le 1)⟩ (write_table (Nat.zero_le 1))
    (R5ZSelfPassBT.inverse.mp shallow) deep (readBT_spec.mpr (read_table le_rfl)) (fun _ => rfl)

theorem strict : encodeHead (base 1 0) < encodeHead (base 1 1) ∧
    forestLT ordinary (trees 1 0) (trees 1 1) ∧ trees 1 0 ≠ trees 1 1 := by
  have g : encodeHead (base 1 0) < encodeHead (base 1 1) := by decide +kernel
  exact ⟨g,second_fee.1.mp g,fun e => g.ne (second_fee.2.mpr e)⟩

/-- 同一低接结构，比较第一个和第二个次数。 -/
theorem parameter {i j k m : ℕ} (a : m ≤ k) (b : j ≤ i) :
    (forestLT ordinary (trees k m) (trees i j) ↔ k < i ∨ k = i ∧ m < j) ∧
    (trees k m = trees i j ↔ k = i ∧ m = j) := by
  have r := same a b
  have e : End 1 [] BTBMS.Tree.empty := .inl ⟨rfl,rfl⟩
  have v : End 1 [R5Z.HistStart.Bare.bar 1 1] R5ZStableScanY.one := .inr ⟨rfl,rfl⟩
  have l : R5ZFullBTPair.pureH 1 k < R5ZFullBTPair.pureH 1 i ↔ k < i := by
    simpa [height,R5ZTipOrder.First] using (height_lt (i:=k+1) (j:=i+1) e e)
  have u : extra 1 m < extra 1 j ↔ m < j := by
    simpa [R5ZTipOrder.First] using (height_lt (i:=m) (j:=j) v v)
  have x : R5ZFullBTPair.pureH 1 k = R5ZFullBTPair.pureH 1 i ↔ k = i := by
    refine ⟨fun h => ?_,by rintro rfl;rfl⟩
    simpa [BTBMS.Tree.cols] using congrArg (fun f : Forest => f.cols.length) h
  have y : extra 1 m = extra 1 j ↔ m = j := by
    refine ⟨fun h => ?_,by rintro rfl;rfl⟩
    simpa [BTBMS.Tree.cols] using congrArg (fun f : Forest => f.cols.length) h
  constructor
  · rw [←r.1]
    dsimp only [base,original]
    rw [enc_lt,cons_lt]
    simp [start,List.cons_lt_cons_iff,Prod.Lex.lt_iff,toLex.injective.eq_iff,l,u,x]
  rw [←r.2]
  have t := (Same.linear (enc_lt (A:=[last 0 k m]) (B:=[last 0 i j])) enc_lt).2
  change encodeHead (R5Z.PhysBT.forest [[],last 0 k m]) =
    encodeHead (R5Z.PhysBT.forest [[],last 0 i j]) ↔ _
  rw [t]
  simp [last,paidAt,x,y]

/-- 同父空价会被后来的正价弹掉，裸写成功不足以反映相等。 -/
abbrev lostFee : R5ZStableInflate.BTree := .mk (.odd 0 [(0,nilFee),(0,delta 0)] []) nilFee

theorem collision : writeBT 1 [lostFee] = some (Many.tableOf [0]) ∧
    readBT (Many.tableOf [0]) = some [Many.item 0] ∧
    ¬(∃ L, R5ZSelfPacketBT.ReadBT L [lostFee]) ∧
    ¬Same (· < ·) (forestLT ordinary) (Many.headOf [0]) (Many.headOf [0])
        [lostFee] [Many.item 0] := by
  have bad : [lostFee] ≠ [Many.item 0] := by simp [lostFee,Many.item]
  have w : writeBT 1 [lostFee] = some (Many.tableOf [0]) := rfl
  have r : readBT (Many.tableOf [0]) = some [Many.item 0] := readBT_spec.mpr (Many.read_tableOf [0])
  refine ⟨w,r,fun img => ?_,fun h => bad (h.2.mp rfl)⟩
  exact bad (Option.some.inj (((R5ZSelfPacketBT.inverse img).mp w).1.symm.trans r))
end R5ZFrontOrdinaryOrder.Checks
