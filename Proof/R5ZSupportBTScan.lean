import R5ZSupportBTMaterial

/-! 逐层枚举真实列。活动宿主只保存已经读完的价与当前槽父。 -/
set_option maxHeartbeats 1500000
namespace R5ZSupportBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan

abbrev Visible := Column × Option ℕ
abbrev Stack := List Visible

def whole (c : Column) : Visible := (c,none)
def active (a : Column) (p : ℕ) : Visible := (a,some p)

structure Mark where
  before : Stack
  current : Column
  rest : Forest

def windows {α : Type} (xs : List α) : List (List α × α × List α) :=
  List.rec (motive:=fun _ => List (List α × α × List α)) []
    (fun a l ws => ([],a,l) :: ws.map (fun w => (a::w.1,w.2))) xs

theorem windows_cons {α : Type} (a : α) (xs : List α) : windows (a :: xs) =
    ([],a,xs) :: (windows xs).map (fun w => (a::w.1,w.2)) := rfl

theorem mem_windows {α : Type} {a : α} {b c xs : List α} :
    (b,a,c) ∈ windows xs ↔ xs = b ++ a :: c := by
  induction xs generalizing b with
  | nil => simp [windows]
  | cons x xs ih =>
    rw [windows_cons]
    cases b with
    | nil => simp [eq_comm]
    | cons y b => simp [ih,and_comm]

def Mark.extend (u : Stack) (m : Mark) := Mark.mk (u ++ m.before) m.current m.rest

def visits (n : ℕ) := Nat.rec (motive:=fun _ => Forest → List Mark) (fun _ => [])
  (fun _ go f => (windows f.cols).flatMap fun ⟨bs,c,cs⟩ =>
    (windows c).flatMap (fun ⟨es,e,_⟩ =>
      (go e.2).map (Mark.extend (bs.map whole ++ [active es e.1]))) ++
    (if cs = [] then [] else [⟨bs.map whole,c,.node cs⟩])) n

variable {n : ℕ} {F : Forest} {m : Mark}

theorem visit_iff : m ∈ visits (n+1) F ↔ ∃ bs c cs, F.cols = bs ++ c :: cs ∧
    ((∃ es p G t a, c = es ++ (p,G) :: t ∧ a ∈ visits n G ∧
      m = a.extend (bs.map whole ++ [active es p])) ∨
    (cs ≠ [] ∧ m = ⟨bs.map whole,c,.node cs⟩)) := by
  unfold visits;dsimp only
  simp only [List.mem_flatMap,Prod.exists,mem_windows,List.mem_append,List.mem_map]
  apply exists_congr;intro bs;apply exists_congr;intro c;apply exists_congr;intro cs
  apply and_congr_right;intro _
  apply or_congr
  · simp only [exists_and_left,eq_comm (a:=m)]
  split <;> simp_all

def respond (p : ℕ) (v : Visible) (q : List Key) :=
  let i := pos (priceRow p v.1) q
  ((v.1[i]?).map Prod.fst).or v.2

def returns (s : Stack) (q : List Key) (n : ℕ) :=
  Nat.rec (motive:=fun _ => ℕ → Bool) (fun _ => false)
    (fun _ go p => if p = 0 then true else
      ((s[p-1]?).bind (fun v => respond p v q)).any go) n

def Mark.pays (m : Mark) :=
  let i := m.before.length + 1
  m.current.getLast?.any fun e => returns m.before (amount (priceRow i m.current)) (i+1) e.1

def Mark.value (m : Mark) := material (m.before.length+1) m.rest

def best (d : Forest) := ((visits (mu d+1) d).filter Mark.pays).foldr
  (fun m b => max m.value b) rootBT

def floorAt (d F : Forest) : Forest :=
  .node ([] :: emit 1 ((scanBlocks F).takeWhile (fun e => decide (d ≤ e))))

def support (d : Forest) := floorAt d (best d)

theorem best_le {d b : Forest} : best d ≤ b ↔ rootBT ≤ b ∧
    ∀ m ∈ visits (mu d+1) d, m.pays = true → m.value ≤ b := by
  unfold best
  generalize visits _ _ = xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.filter_cons];split <;> simp_all;tauto

theorem best_ge {d : Forest} (h : m ∈ visits (mu d+1) d) (p : m.pays = true) :
    m.value ≤ best d := (best_le (d:=d) (b:=best d)).mp le_rfl |>.2 _ h p

theorem best_primary {d : Forest} (p : DoubleBlock d) : primary d ≤ best d := by
  obtain ⟨cs,h⟩ := p.start
  by_cases z : cs = []
  · subst cs
    have t : primary d = rootBT := by rw [primary,h];rfl
    rw [t];exact (best_le.mp (le_refl (best d))).1
  rw [primary,h]
  exact best_ge (m:=⟨[],doubleRoot,.node cs⟩)
    (visit_iff.mpr ⟨[],doubleRoot,cs,h,.inr ⟨z,rfl⟩⟩) rfl
end R5ZSupportBT
