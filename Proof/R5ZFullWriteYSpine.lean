import R5ZFullWriteYReduced
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZFullWriteY.Reduced
open R5Z R5Z.Fee R5Z.Outer R5Z.Failure R5ZStableScanY
open R5ZStableLineY (Key strict)
open OmegaY.Normalization.Scale Table

def debit (j : ℕ) (c : ℕ × YPacket) : Option Key := do
  guard (j = c.1)
  value c.2

/-- 每跨过一个已付整次，从实际父的费用剥去一件。若仍有高孩子，
    递归会核验它的整次前缀比本列长一，正好处理最低承载界的严格分支。 -/
def runStep (next : ℕ → List YTree → Option (List Symbol)) (j : ℕ) : List YTree → Option (List Symbol)
  | [] => some []
  | [.mk (.odd n cs hs) (.mk [] [])] => do
    guard (n = j)
    let fees ← cs.mapM (debit j)
    let [a] ← inheritFees j j fees | none
    let row ← free j a (!hs.isEmpty)
    return strict row :: (← next (j+1) hs)
  | _ => none

def run : ℕ → ℕ → List YTree → Option (List Symbol) :=
  Nat.rec (motive := fun _ => ℕ → List YTree → Option (List Symbol))
    (fun _ xs => if xs.isEmpty then some [] else none) (fun _ => runStep)

theorem run_next (k : ℕ) : run (k+1) = runStep (run k) := rfl

def write (fuel : ℕ) (ts : List YTree) : Option Y := do
  let rows ← run fuel 0 ts
  return (LetterRun.decode (← fill rows)).drop 2

theorem fees (i j : ℕ) (p : YPacket) (a : Key) (e : value p = some a) :
    (List.replicate i (j,up (1,0)) ++ [(j,p)]).mapM (debit j) = some (List.replicate i D ++ [a]) := by
  have h (x : YPacket) : debit j (j,x) = value x := by simp [debit,guard]
  induction i with
  | zero => simp [h,e]
  | succ i ih =>
    rw [List.replicate_succ,List.cons_append,List.mapM_cons,h,
      show value (up (1,0)) = some D from rfl,Option.bind_eq_bind,Option.bind_some,ih,
      List.replicate_succ,List.cons_append];rfl

def headAt (j : ℕ) (p : YPacket) (hs : List YTree) : List YTree :=
  [.mk (.odd j (List.replicate j (j,up (1,0)) ++ [(j,p)]) hs) empty]

theorem last (j : ℕ) : run 1 j (headAt j (up (0,1)) []) = some [own j] := by
  rw [headAt,empty,run_next,runStep]
  simp only [guard,if_true,Option.pure_def,Option.bind_eq_bind,Option.bind_some,
    fees j j _ I (show value (up (0,1)) = some I from rfl),inherited,
    List.isEmpty_nil,Bool.not_true,private_end]
  rfl

theorem step (k j : ℕ) (hs : List YTree) (e : hs ≠ []) :
    run (k+1) j (headAt j (up (1,0)) hs) = (run k (j+1) hs).map (own j :: ·) := by
  rw [headAt,empty,run_next,runStep]
  have t : (!hs.isEmpty) = true := by cases hs <;> simp_all
  simp only [guard,if_true,Option.pure_def,Option.bind_eq_bind,Option.bind_some,
    fees j j _ D (show value (up (1,0)) = some D from rfl),inherited,t,saturated_end]
  cases run k (j+1) hs <;> rfl
end R5ZFullWriteY.Reduced
