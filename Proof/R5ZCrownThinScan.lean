import R5ZCrownThinDecode

/-! 用剩余列数作界。从位置 2 起先看数字，再看底父的格。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.CrownThin
open OmegaY.Normalization Scale Machine R5Series
open OmegaY.Expansion Dynamics
open Letter
variable {w : Expr} {n j : ℕ}

def digit (w : Word) (j : ℕ) := w[j]?.getD 0

def stopAt (w : Word) (R : Sheet) (j : ℕ) := decide (digit w j ≤ 4) || low R j

def scan (w : Word) (R : Sheet) (j k : ℕ) :=
  Nat.rec (motive:=fun _ => ℕ → ℕ) id
    (fun _ next i => if stopAt w R i then i else next (i+1)) k j

theorem scan_succ (w : Word) (R : Sheet) (j k : ℕ) :
    scan w R j (k+1) = if stopAt w R j then j else scan w R (j+1) k := rfl

theorem digit_eq {a : Word} (h : j < a.length) : digit a j = a[j] := by
  rw [digit,List.getElem?_eq_getElem h];rfl

theorem stopAt_iff (b : R5Z.Thin.Block w) (h : 2 ≤ j) (l : j < len w) :
    stopAt w.val (input w.val) j = true ↔ Stop w j := by
  rw [stopAt,Bool.or_eq_true,decide_eq_true_eq,digit_eq l,low_iff b h l,
    Stop,or_iff_right l.ne]
  exact ⟨fun e => ⟨l,e⟩,fun ⟨_,e⟩ => e⟩

theorem halt_le (g : Halt w n) : n ≤ len w := by
  rcases g.2.1 with e|⟨l,_⟩
  · exact e.le
  exact l.le

theorem scan_to (b : R5Z.Thin.Block w) (g : Halt w n) (k : ℕ) (l : 2 ≤ j)
    (h : j ≤ n) (d : j + k = len w) : scan w.val (input w.val) j k = n := by
  have u := halt_le g
  induction k generalizing j with
  | zero => change j = n;omega
  | succ k ih =>
    rw [scan_succ]
    have a := stopAt_iff b l (by omega)
    rcases h.eq_or_lt with rfl|c
    · rw [if_pos (a.mpr g.2.1)]
    rw [if_neg (mt a.mp (g.2.2 _ l c))]
    exact ih (by omega) c (by omega)

theorem scan_eq (b : R5Z.Thin.Block w) (g : Halt w n) :
    scan w.val (input w.val) 2 (w.val.length-2) = n :=
  scan_to b g _ le_rfl g.1 (Nat.add_sub_of_le (R5Z.Thin.thin_length b.toThin))

end R5Z.CrownThin
