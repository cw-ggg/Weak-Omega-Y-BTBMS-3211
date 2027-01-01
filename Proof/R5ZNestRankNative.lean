import R5ZEvenYNested
import R5LowRun

/-! 单独验证一个八位母词。末位差一，故在共同展开区内整块复制单字 28。 -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace R5ZNestRank
open R5Z R5Z.Outer R5Z.Fee
open R5ZSelfWriteY (Valid Returns from_rows)
open R5ZEvenY (extendedTable extended_native direct)
open R5ZZoneYRun (fullHead)
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics
open OmegaY.Normalization.Bridge
open TBMSY.Transport (copy_blocks reps)

def original (n : ℕ) := [1,2,4,8,13,20] ++ List.replicate n 28

def seedGrid : LetterRun.Grid := extendedTable true ++ [List.replicate 7 (some ground)]

theorem seed_ok : Valid seedGrid ∧ Returns seedGrid 1 := by
  unfold Valid Returns;decide +kernel

theorem seed_digits : LetterRun.decode seedGrid = [1,2,4,8,13,20,28,29] := by
  rw [R5ZFullWriteY.digits_eq];decide +kernel

theorem start : ∃ s : GeneratedExpr, s.val.val = [1,2,4,8,13,20,28,29] := by
  obtain ⟨s,e,_,a,_⟩ := from_rows seed_ok.1 seed_ok.2
  have f : s.val = fullHead [4,8,13,20,28,29] := e.trans seed_digits
  have h := (direct f ⟨[8,13,20,28,29],rfl,by decide⟩ a).1.1
  exact ⟨⟨s,h⟩,f⟩

theorem repeat_one (n : ℕ) : reps [28] n = List.replicate n 28 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [reps,ih,List.replicate_succ']

theorem grow (s : GeneratedExpr) (e : s.val.val = [1,2,4,8,13,20,28,29]) (n : ℕ) :
    (next s.val n).val = original (n+1) := by
  have d : Desc s.val (seed 2) := (in_interval _).mpr ⟨s.property,by
    change List.Lex (· < ·) s.val.val [1,4]
    rw [e];exact .cons (.rel (by decide : 2 < 4))⟩
  have h := common ⟨s.val,d⟩ s.val (.refl _) n
  have u : (read s.val).values = [1,2,4,8,13,20] ++ (28::[]) ++ [28+1] := e
  rw [h,copy_blocks u (by simp),repeat_one];rfl

theorem native (n : ℕ) : ∃ s : GeneratedExpr, s.val.val = original n := by
  cases n with
  | zero =>
    obtain ⟨f,_,_,s,e,_,l,_⟩ := extended_native false
    exact ⟨⟨s,(direct e f.1.1.1 l).1.1⟩,e⟩
  | succ n =>
    obtain ⟨s,e⟩ := start
    exact ⟨⟨_,s.property.next n⟩,grow s e n⟩
end R5ZNestRank
