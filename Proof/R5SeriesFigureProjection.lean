import R5SeriesFigurePlus

/-! 公开双头路径的普通侧识别器。扫描状态只保存普通森林。 -/
set_option autoImplicit false
namespace R5Series.Figure.Project
open BTBMS (Forest)

def cutB (y : Forest) (n : ℕ) : Forest := .node (y.cols.take n)

def topB (y : Forest) (i : ℕ) := match (R4Validity.enc y).columns[i]? with
  | some (.snoc _ (m+1) _) => m
  | _ => 0

def lowerB (N i : ℕ) (y : Forest) : Forest :=
  cutB ((BTBMS.expand (cutB y (i+1)) (N-i)).getD .empty) N

def scanB (x : Forest) (N : ℕ) : ℕ → ℕ → Forest → Option Forest :=
  Nat.rec (motive := fun _ => ℕ → Forest → Option Forest)
    (fun i y => if i = N then some y else none)
    (fun _ again i y =>
      if i = N then some y else
      if decide (cutB y (i+1) = cutB x (i+1)) then again (i+1) y else
      if 0 < topB y i then again i (lowerB N i y) else none)

def runB (x : Forest) (K N : ℕ) : Option Forest :=
  if 3 ≤ N then scanB x N (budget N) 3 (Ladder.ordinary 8 K (some (N-3))) else none

def accept (x : Forest) : Bool :=
  decide (runB x (tierB x) (R4Validity.enc x).columns.length = some x)

theorem scanB_eq (x : Forest) (N n i : ℕ) (p : Data) :
    scanB x N n i p.2 = (scan (checkB x) N n i p).map Prod.snd := by
  induction n generalizing i p with
  | zero =>
    rw [scan_zero]
    change (if i = N then some p.2 else none) = _
    split <;> rfl
  | succ n ih =>
    rw [scan_succ]
    change (if i = N then some p.2 else
      if checkB x (i+1) p then scanB x N n (i+1) p.2 else
      if 0 < top p i then scanB x N n i (lower N i p).2 else none) = _
    rw [ih,ih]
    split
    · rfl
    split
    · rfl
    split <;> rfl

theorem runB_eq (x : Forest) (K N : ℕ) :
    runB x K N = (run K N (checkB x)).map Prod.snd := by
  unfold runB run
  split
  · exact scanB_eq x N (budget N) 3 (seed K (N-3))
  rfl

theorem accept_toWeak (x : Forest) : accept x = true ↔ ∃ s, toWeak x = some s := by
  rw [accept,decide_eq_true_eq,runB_eq]
  unfold toWeak
  cases run (tierB x) (R4Validity.enc x).columns.length (checkB x) with
  | none => simp
  | some p => by_cases h : p.2 = x <;> simp [h]

theorem accept_iff (x : BTBMS.Forest) : accept x = true ↔ ∃ K s, Reach K (s,x) := by
  simp only [accept_toWeak,← inverse,graph]
  exact exists_comm

end R5Series.Figure.Project
