import R5ZBareClockRank
import OneYTruth.BareGap.Width
/-! 沿用上游几何脚本的编码、分支及 KB 比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZBareClock
open OneY.PairPTO Ordinal
open R5ZYLiftPosition (point)
open scoped Ordinal
noncomputable section

abbrev Y := OmegaY.PTO.rho (point false)

theorem fixed : ω ^ Y = Y := by
  rw [Y,←OmegaY.Normalization.generated_rank]
  exact (R5ZYLiftPosition.actual_entry false).1.2

theorem clock_lt (m : ℕ) : clock m < Y := by
  rw [Y,←exact_clock]
  exact (strict (Nat.lt_succ_self _)).trans_le (Ordinal.le_iSup clock _)

theorem valid {α : Type} [Primcodable α] {n : α → ℕ} {p : α → List ℕ}
    (hn : Primrec n) (hp : Primrec p) :
    PrimrecPred fun z => (Scripts.branch 2).valid (startAt (n z)) (p z) := by
  have a : Primrec (fun z : ((α × ℕ) × ℕ) × ℕ => z.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have x : Primrec (fun z : ((α × ℕ) × ℕ) × ℕ => z.1.2) := Primrec.snd.comp Primrec.fst
  have e := Scripts.primrec_pack (D := fun _ => first) (Primrec.const 2) hn
    (Primrec.ite (Primrec.eq.comp a (Primrec.const 0)) (Primrec.succ.comp x)
      (Primrec.ite (Primrec.eq.comp x Primrec.snd)
        (Primrec.succ.comp (Primrec.nat_min.comp x (Primrec.const 1))) (Primrec.const 1)))
  have r := Scripts.primrec_evalB (Primrec.const 2) hp (Primrec.option_some.comp e)
  refine (Primrec.eq.comp (Primrec.option_isSome.comp r) (Primrec.const true)).of_eq ?_
  intro z
  rw [Scripts.valid_iff]
  change (Scripts.evalB 2 (p z) ((some (startAt (n z))).map (Scripts.pack 2))).isSome = true ↔ _
  simp only [Scripts.evalB_pack,Option.isSome_map]

def compare := (Scripts.branch 2).lt startAt

theorem recursive : PrimrecRel compare :=
  (Scripts.branch 2).primrec_lt startAt (valid Primrec.fst Primrec.snd)

theorem order : IsWellOrder ℕ compare := (Scripts.branch 2).orderSum startAt acc

theorem exact_order : letI := order; type compare = Y := by
  letI := order
  have h : IsLUB (Set.range clock) Y := by
    rw [Y,←exact_clock];exact isLUB_ciSup bddAbove_of_small
  exact (Scripts.branch 2).type_sum_eq startAt acc fixed h clock_lt

def block (m : ℕ) :=
  letI := (Scripts.branch 2).order (acc m)
  type ((Scripts.branch 2).before (startAt m))

theorem limits (m : ℕ) : clock m < block m ∧ block m ≤ ω ^ clock m + 1 := by
  let B := Scripts.branch 2
  letI := B.order (acc m)
  exact ⟨(B.rank_le_root (acc m)).trans_lt (typein_lt_type _ _),B.type_le (acc m)⟩
end
end R5ZBareClock
