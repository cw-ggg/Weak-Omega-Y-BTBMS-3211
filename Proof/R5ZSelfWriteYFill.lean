import R5ZSelfWriteYEnd
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace R5ZSelfWriteY
open R5Z R5Z.Fee R5Z.Outer R5Z.Failure R5ZStableScanY
open R5ZStableLineY (Key unit strict)
open R5ZFullWriteY
open OmegaY.Normalization.Scale Table
open R5ZFullRealY (lo hi)
open R5Z.LetterRun

def firstLine : Line := [some ground,some secondRow,some (hi 0)]
def middleLine : Line := [some ground,some secondRow,some (hi 0),some (lo 1),some ground]
def table : Grid := anchors ++ [firstLine,firstLine ++ [some (hi 1)],middleLine,
  middleLine ++ [some (bare 5 0)]]

def w : Y := [4,9,24,38,79]
def y : Y := [1,3,10,11,2,5,15,24,51]

/-- 任意追加预算只在这条链的末端被丢弃。 -/
theorem last_run (k : ℕ) : run (k+1) 6 5 path2 [lastTree] = some [finalRow] := by
  rw [run_succ,step,lastTree,empty,node]
  have e : path2.take (2+1) = path2 := rfl
  have r : reuse 5 2 path2 tailCharges = none := rfl
  have l : path2.length = 3 := rfl
  simp only [l,show 2 < 3 by decide,List.isEmpty_nil,or_self,and_self,guard,if_true,Option.pure_def,
    Option.bind_eq_bind,Option.bind_some,e,read_costs.2.2,r,Option.isNone_none,allocated_tail,
    show terminal.bridge = none from rfl,issued.2.2.2,run_empty]
  rfl

theorem low_run (k : ℕ) : run (k+3) 4 3 path1 [issuer] = some [own 1,visible,finalRow] :=
  joined_later (p:=path0) (j:=1) (k:=k+1) (v:=5) rfl [lastTree] (a:=bare 5 0)
    (rs:=[]) (tail:=[]) (by decide) (last_run k)

theorem render_all (k : ℕ) : R5ZSelfWriteY.renderBudget (k+4) forest = some trace := by
  rw [R5ZSelfWriteY.renderBudget,forest,run_succ,step,empty,node]
  change ((run (k+3) 4 3 path1 [issuer]).bind fun a =>
    (run (k+3) (4+a.length) 3 path0 []).bind fun b => some ([own 0] ++ (a ++ b))) = _
  rw [low_run,Option.bind_some,run_empty];rfl

theorem budget (m : ℕ) : R5ZSelfWriteY.renderBudget m forest = if 4 ≤ m then some trace else none := by
  rcases le_or_gt 4 m with h|h
  · rw [if_pos h,← Nat.sub_add_cancel h];exact render_all _
  have d : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases d with rfl|rfl|rfl|rfl <;> decide +kernel

theorem rendered : R5ZSelfWriteY.render forest = some trace := render_all 316
theorem filled : fill trace = some table := by decide +kernel
theorem decoded : decode table = 1 :: 2 :: w := by rw [digits_eq];decide +kernel

theorem written : R5ZSelfWriteY.writeY forest = some w := by
  unfold R5ZSelfWriteY.writeY writeBudget
  rw [show R5ZSelfWriteY.renderBudget 320 forest = some trace from rendered,
    Option.bind_eq_bind,Option.bind_some,filled,Option.bind_eq_bind,Option.bind_some,decoded]
  rfl
end R5ZSelfWriteY
