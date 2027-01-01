import R5ZHistPrefixScan
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}
variable {t : Patch}

theorem earlyNext (er : Early x s) : Early (x+1) s := by
  intro k e
  obtain ⟨D,rfl⟩ := er _ e
  exact ⟨_,(key_remount (Nat.le_succ x) D).symm⟩

theorem crownUp (ear : Earlier x b) (k : KeyOK x s) (a : KeyOK x Q) (lt : Q < s) (P : Stack) :
    move x 1 (crown x b s P) = crown (x+1) (headColumn x (x+1) b Q) s (P.map (move x 1)) := by
  rw [← crown_shift ear k.2.2,← move_square (Nat.le_succ x),
    ← crown_shift (reply_earlier ear a.2.2) (earlyNext k.2.2),List.length_map]
  apply congrArg (move (x+1+1) P.length)
  apply (price_eq (x+1+1) _ _).mp
  rw [moved_reply ear k.2.2,head_relative (by omega) _ (earlyNext k.2.2),reply,reply,
    (higherRest a.2.2 a.1 k.1 lt b).2]

theorem crownUpLow (ear : Earlier x b) (n : Noninc (tokens (priceRow x b))) (k : KeyOK x s) (P : Stack) :
    Below (x+1) s (x+1+1+(P.map (move x 1)).length) (move x 1 (crown x b s P)) := by
  rw [List.length_map,show x+1+1+P.length=x+1+P.length+1 by omega]
  exact under_shift 1 (by omega) k.2.2 (crown_below ear n k.2.2 k.1 P)

/-- 在下层尚未办理的高门处取字面 (6.1)。空余串时另列首次纯口例外。 -/
def Higher (A : Stack) (b : Column) (Q : List Key) (V : Forest) (s : List Key) : Prop :=
  let x := A.length
  let c := headColumn x (x+1) b Q
  Raw (A ++ [b]) c V s ∧ (rest (priceRow x b) s = [] → pureTop (x+1) c V ≠ some s)
end R5Z.HistPrefix
