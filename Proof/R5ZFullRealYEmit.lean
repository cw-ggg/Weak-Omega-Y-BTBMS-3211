import R5ZFullRealYFree
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5ZFullRealY
open R5Z R5Z.Fee R5Z.Outer R5Z.Failure R5ZStableScanY
open R5ZStableLineY (Key unit leaf base add difference)
open R5ZFullWriteY R5ZFullWriteY.Reduced
open OmegaY.Normalization.Scale Table
variable {i j k n : ℕ} {a : Key}

def sum (rs : List Row) (xs : Fees) := rs.foldl (fun t v => add t v.2) xs

theorem sum_low (i k : ℕ) : sum (lows i k) (paid i) = pre i [K (i+k)] := by
  induction k with
  | zero => exact paid_add _ (can_pay _) (top_lt _).le
  | succ k ih =>
    rw [lows_step,sum,List.foldl_append]
    change add (sum (lows i k) (paid i)) [K (i+k+1)] = _
    rw [ih];exact add_low _ (top_lt _).le (incK (Nat.lt_succ_self _))

theorem sum_blocks (n i : ℕ) : sum (blocks n i) [] = paid i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [blocks_step,sum,List.foldl_append,List.foldl_append]
    change add (sum (lows i _) (sum (blocks n i) [])) [D] = _
    rw [ih,sum_low,add_D];rfl

theorem cap_sum (j : ℕ) :
    add (sum (axisAt (j+1)).rows.dropLast []) [K (j+1)] = pre j [K (j+1)] := by
  rw [axisAt];dsimp only
  rw [blocks_step];simp only [List.dropLast_concat,sum,List.foldl_append]
  change add (sum (lows j _) (sum (blocks (j+1) j) [])) [K (j+1)] = _
  rw [sum_blocks,sum_low,Nat.add_sub_cancel,Nat.sub_self,Nat.add_zero]
  exact add_low _ (top_lt _).le (incK (Nat.lt_succ_self _))

theorem restore_axis (j : ℕ) :
    (axisAt (j+1)).rows.dropLast ++ [(hi j,[D])] = (axisAt (j+1)).rows := by
  simp [axisAt,blocks_step]

theorem mark_lt {xs ys : Fees} (j : ℕ) (h : xs < ys) :
    xs.map (fun v => toLex (j,v)) < ys.map (fun v => toLex (j,v)) := by
  induction h with
  | nil => exact List.Lex.nil
  | rel l => exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,l⟩))
  | cons _ ih => exact List.Lex.cons ih

theorem read_fees (j i : ℕ) {p : YPacket} (v : value p = some a) :
    (List.replicate i (j,up (1,0)) ++ [(j,p)]).mapM readCost =
      some ((pre i [a]).map fun b => toLex (j,b)) := by
  have e : readCost (j,p) = some (toLex (j,a)) := by simp [readCost,v]
  induction i with
  | zero => simp [e,pre]
  | succ i ih =>
    rw [List.replicate_succ,List.cons_append,List.mapM_cons,
      show readCost (j,up (1,0)) = some (toLex (j,D)) from rfl,
      Option.bind_eq_bind,Option.bind_some,ih,pre,pre,List.replicate_succ,List.cons_append];rfl

open R5ZFullReadY (batchFee)

def lastKey (n j : ℕ) := if j+1 < n then D else I

theorem read_batch (n j : ℕ) :
    (batchFee [] ([1] : Y) n j).mapM readCost = some (charges j (lastKey n j)) := by
  rw [batchFee,lastKey];split
  · exact read_fees _ _ (show value (up (1,0)) = some D from rfl)
  exact read_fees _ _ (show value (up (0,1)) = some I from rfl)

def child (n j : ℕ) (hs : List YTree) : YTree := .mk (.odd j (batchFee [] [1] n j) hs) empty

theorem explicit (j n : ℕ) (hs : List YTree) :
    explicitHigh (j+1) ((pre j [K (j+1)]).map fun b => toLex (j+1,b)) true
      [child n (j+1) hs] = some true := by
  have t := mark_lt (j+1) (carrier j (j+1) [lastKey n (j+1)])
  simpa [child,empty,explicitHigh,read_batch,charges,pre,K] using t

theorem emitD (j n : ℕ) (hs : List YTree) :
    saturated (j+3) (j+2) (j+1) (granted j (finishD j)) [child n (j+1) hs] =
      some ⟨axisAt (j+1),[own j]⟩ := by
  have c := cap_sum j
  unfold sum at c
  have b : R5ZFullWriteY.bound (j+1) D = K (j+1) := rfl
  simp only [saturated,granted,finishD,List.nil_append,List.head?_cons,Option.bind_eq_bind,
    Option.bind_some,entry,ofLex_toLex,guard,if_true,Option.pure_def,lastHigh,b,c,
    show pureFee D = true from rfl,explicit,restore_axis]
  simp [costD.ne.symm]
  rfl

theorem emitI (j : ℕ) :
    saturated (j+3) (j+2) (j+1) (granted j (finishI j)) [] =
      some ⟨(finishI j).axis,[own j]⟩ := by
  simp [saturated,granted,finishI,entry,guard,lastLow,grant,costI.ne.symm,
    show (lo j).q = j+2 from rfl,show pureFee I = false from rfl]
  rfl
end R5ZFullRealY
