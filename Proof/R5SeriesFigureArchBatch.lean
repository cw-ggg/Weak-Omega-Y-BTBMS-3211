import R5SeriesFigureArchOld

/-! 把双头扫描的相同步数按长度分组，避免按三次界预构造同样深的函数链。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}
namespace Batch
open BTBMS (Forest)

abbrev Search := ℕ → Forest → Option Forest

def run (f : Search → Search) (n : ℕ) (last : Search) : Search :=
  (Nat.rec (motive:=fun _ => Unit → Search) (fun _ => last)
    (fun _ prior _ => f (fun i x => prior () i x)) n) ()

theorem run_eq (f : Search → Search) (n : ℕ) : run f n = f^[n] := by
  induction n with
  | zero => rfl
  | succ n ih => funext x;rw [Function.iterate_succ_apply',← ih];rfl

def step (f : All.Test) (N : ℕ) (again : Search) (i : ℕ) (x : Forest) :=
  if i = N then some x else if f (i+1) x then again (i+1) x else
    if 0 < All.first x i then again i (All.shift N i x) else none

def stop (N : ℕ) (i : ℕ) (x : Forest) := if i = N then some x else none

theorem iter (f : All.Test) (N n : ℕ) : (step f N)^[n] (stop N) = All.scan f N n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih];rfl

def grouped (f : All.Test) (N : ℕ) :=
  run (run (run (step f N) (N+1)) (N+1)) (N-3+1) (stop N)

theorem grouped_eq (f : All.Test) (N : ℕ) : grouped f N = All.scan f N (All.budget N) := by
  rw [grouped,run_eq,run_eq,run_eq,← Function.iterate_mul,← Function.iterate_mul,iter,Nat.mul_comm _ (N-3+1),Nat.mul_left_comm];rfl

def search (K N : ℕ) (f : All.Test) :=
  if 3 ≤ N then grouped f N 3 (Ladder.ordinary 8 K (some (N-3))) else none

theorem search_eq (K N : ℕ) (f : All.Test) : search K N f = All.run K N f := by rw [search,grouped_eq];rfl

def weak (s : List ℕ) : Option Forest := do
  let x ← search (tierY s) (s.length-2) (All.checkY s)
  if s = All.decode x then some x else none

def ordinary (x : Forest) :=
  if search (tierB x) x.cols.length (All.checkB x) = some x then some (All.decode x) else none

theorem weak_eq (s : List ℕ) : weak s = All.toOrdinary s := by rw [weak,search_eq];rfl

theorem ordinary_eq (x : Forest) : ordinary x = All.toWeak x := by
  simp only [ordinary,All.toWeak,All.accept,search_eq,decide_eq_true_eq]

def baseY (s : List ℕ) := if indexY s = s.length-2 then (weak s).map (s,·) else none

def baseB (x : Forest) := if indexB x = x.cols.length then (ordinary x).map (·,x) else none

theorem left (s : List ℕ) : baseY s = Reader.weak.base s := by
  rw [baseY,weak_eq];split
  · rfl
  rename_i h
  refine Eq.symm (Option.eq_none_iff_forall_not_mem.mpr ?_)
  intro p f
  obtain ⟨⟨_,g⟩,e⟩ := (Reader.weak.base_eq _ _).mp f
  change p.1 = s at e;apply h;rw [← e,(all_indices g).1,g.len,Nat.add_sub_cancel]

theorem right (x : Forest) : baseB x = Reader.ordinary.base x := by
  rw [baseB,ordinary_eq];split
  · rfl
  rename_i h
  refine Eq.symm (Option.eq_none_iff_forall_not_mem.mpr ?_)
  intro p f
  obtain ⟨⟨_,g⟩,e⟩ := (Reader.ordinary.base_eq _ _).mp f
  change p.2 = x at e;apply h;rw [← e,(all_indices g).2,Nest.Floor.wide]

def weakSide : Fall.Side (List ℕ) := { Fall.Side.weak with
  base := baseY
  base_eq := by intro s p; rw [left];exact Reader.weak.base_eq _ _ }

def ordinarySide : Fall.Side Forest := { Fall.Side.ordinary with
  base := baseB
  base_eq := by intro x p;rw [right];exact Reader.ordinary.base_eq _ _ }

def positive (i : ℕ) (q : Data) : Bool := decide
  (weak q.1 = some q.2 ∧ 3 ≤ i ∧ width q = i+1 ∧ top q i = 0 ∧ 0 < All.first q.2 i)

def zero (K j : ℕ) (p : Data) := decide (weak p.1 = some p.2 ∧
  tierY p.1 = K ∧ 3 ≤ j ∧ width p = j+1 ∧ top p j = 0 ∧ All.first p.2 j = 0)

theorem positive_eq (i : ℕ) (p : Data) : positive i p = verify i p := by
  apply Bool.eq_iff_iff.mpr;simp only [positive,verify,decide_eq_true_eq,weak_eq];rfl

theorem zero_eq (K j : ℕ) (p : Data) : zero K j p = Zero.check K j p := by
  apply Bool.eq_iff_iff.mpr;simp only [zero,Zero.check,decide_eq_true_eq,weak_eq];rfl

end Batch
end R5Series.Figure.Gate.Arch
