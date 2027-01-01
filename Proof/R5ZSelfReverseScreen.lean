import R5ZSelfReverseBand
/-! 将普通列前缀区间送入 HZY 的算术验史簿。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5ZSelfReverse
open R5ZHZYCover Encodable R4Validity OneY.PairPTO.ACA Second R5WCode
open R5WReselectReview (Cut)
open R5PointAnchor (code)
open R5TriProbe (R)
open scoped R5WCode
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}

def literal (k : ℕ) : Raw.Func := fun A _ => Nat.rec A.zero (fun _ u => A.S u) k

theorem numeral (k : ℕ) : Raw.PR (literal k) := by
  induction k with
  | zero => exact Raw.PR.zero
  | succ k ih => exact ih.succ

theorem standard_lit (k u : ℕ) : literal k RawModel.standardModel u = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

def accept (n : ℕ) : Raw.Pred := fun {_} _ _ {V} A i =>
  (R5ZHZYScr.screen 2 0).pass V i ∧
  ¬ V (indexOf decoder.compare.program) i (literal (encode (code (slim n))) A i) ∧
    V (indexOf decoder.compare.program) i (literal (encode (code (gate n))) A i)

theorem program (n : ℕ) : Raw.PRPred (accept n) := by
  let s := R5ZHZYScr.screen 2 0
  exact (call_pr _ s.bit.bounded Raw.PR.id Raw.PR.id).and
    ((call_pr _ decoder.compare.bounded Raw.PR.id (numeral _)).neg.and
      (call_pr _ decoder.compare.bounded Raw.PR.id (numeral _)))

def screen (n : ℕ) : Screen := (Screen.uniform (program n)).choose

theorem pass (n : ℕ) (A : RawModel W) (i : N) : (screen n).pass W i ↔ accept n A i :=
  (Screen.uniform (program n)).choose_spec.2 A i

theorem keep (n : ℕ) (E : BTBMS.Forest) : (screen n).keep (encode (enc E)) ↔
    R5ZHZYPhys.P 2 0 E ∧ (slim n).val.val ≤ E ∧ E < (gate n).val.val := by
  rw [screen,(Screen.uniform (program n)).choose_spec.1,accept,Screen.pass,
    (R5ZHZYScr.screen 2 0).bit.std,R5ZHZYScr.keep,standard_lit,standard_lit,
    decoder.compare.std,decoder.compare.std,precedes,precedes,Denumerable.ofNat_encode,
    Denumerable.ofNat_encode,Denumerable.ofNat_encode,code,code,lt_iff,lt_iff,not_lt]

theorem keep_iff (n : ℕ) (x : Cut) : (screen n).keep (encode (code x)) ↔ Ext n x := by
  rw [code,keep,←not_lt,←R5TriProbe.compare,←R5TriProbe.compare,not_lt,←interval]
  exact and_iff_right_of_imp physical
end
end R5ZSelfReverse
