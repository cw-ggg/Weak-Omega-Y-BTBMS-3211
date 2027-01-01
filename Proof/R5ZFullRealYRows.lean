import R5ZFullWriteY
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5ZFullRealY
open R5Z R5Z.Fee R5Z.Outer R5Z.Failure R5ZStableScanY
open R5ZStableLineY (Key unit leaf base add difference)
open R5ZFullWriteY R5ZFullWriteY.Reduced
open OmegaY.Normalization.Scale Table
variable {i j k n : ℕ} {a : Key}

abbrev Row := Addr × Fees
abbrev K (j : ℕ) := top 0 j
def pre (i : ℕ) (xs : Fees) := List.replicate i D ++ xs

theorem pre_step (i : ℕ) (xs : Fees) : pre (i+1) xs = pre i (D::xs) := by
  simp [pre,List.replicate_succ' (n:=i)]

theorem pre_lt {xs ys : Fees} (i : ℕ) (e : xs < ys) : pre i xs < pre i ys := by
  induction i with
  | zero => exact e
  | succ i ih =>
    simp only [pre,List.replicate_succ,List.cons_append]
    exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl,ih⟩)

theorem add_pre (i : ℕ) {x : Key} (h : x ≤ D) : add (pre i []) [x] = pre i [x] := by
  cases i with
  | zero => rfl
  | succ i =>
    simp only [add,pre,List.append_nil,List.reverse_replicate]
    rw [List.replicate_succ,List.dropWhile_cons,if_neg (by simp [h.not_gt]),← List.replicate_succ,List.reverse_replicate]

theorem add_low (i : ℕ) {x y : Key} (h : y ≤ D) (l : x < y) :
    add (pre i [x]) [y] = pre i [y] := by
  simpa [add,pre,l] using (add_pre i h)

theorem diff_pre (i : ℕ) (xs ys : Fees) : difference (pre i xs) (pre i ys) = difference xs ys := by
  induction i with
  | zero => rfl
  | succ i ih => simpa [difference,pre,List.replicate_succ] using ih

theorem incK (l : i < j) : K i < K j :=
  Prod.Lex.lt_iff.mpr (.inr ⟨rfl,Prod.Lex.lt_iff.mpr (.inr ⟨rfl,l⟩)⟩)

def lo (i : ℕ) := bare (i+2) 0
def hi (i : ℕ) := bare (i+2) 1
def ext (i j : ℕ) := (hi i).tip (j+2) 0

/-- 一个本名零次和 k 个延长，按中间父的出现次序登记。 -/
def lows (i : ℕ) : ℕ → List Row :=
  Nat.rec (motive := fun _ => List Row) [(lo i,[K i])]
    (fun k rs => rs ++ [(ext i (i+k+1),[K (i+k+1)])])

theorem lows_zero (i : ℕ) : lows i 0 = [(lo i,[K i])] := rfl
theorem lows_step (i k : ℕ) : lows i (k+1) = lows i k ++ [(ext i (i+k+1),[K (i+k+1)])] := rfl

/-- 深度 n 的父轴，截到前 i 个完整块。 -/
def blocks (n : ℕ) : ℕ → List Row :=
  Nat.rec (motive := fun _ => List Row) ({} : Axis).rows
    (fun i rs => rs ++ lows i (n-1-i) ++ [(hi i,[D])])

theorem blocks_zero (n : ℕ) : blocks n 0 = ({} : Axis).rows := rfl
theorem blocks_step (n i : ℕ) : blocks n (i+1) = blocks n i ++ lows i (n-1-i) ++ [(hi i,[D])] := rfl

def holds (j : ℕ) : ℕ → List Holder :=
  Nat.rec (motive := fun _ => List Holder) [] (fun i rs => rs ++ [⟨hi i,pre i [K j],K (j+1)⟩])

theorem holds_zero (j : ℕ) : holds j 0 = [] := rfl
theorem holds_step (j i : ℕ) : holds j (i+1) = holds j i ++ [⟨hi i,pre i [K j],K (j+1)⟩] := rfl

def axisAt (n : ℕ) : Axis := ⟨blocks n n,holds (n-1) n⟩
def prev : ℕ → Addr
  | 0 => secondRow
  | i+1 => hi i

def paid : ℕ → Fees
  | 0 => base
  | i+1 => pre (i+1) []

def stageAt (j i : ℕ) : Allocation :=
  {axis := ⟨blocks (j+1) i,holds j i⟩, total := paid i,last := prev i}

def lowAt (i : ℕ) : ℕ → Addr
  | 0 => lo i
  | k+1 => ext i (i+k+1)

def pending (j i k : ℕ) : Allocation :=
  {axis := ⟨blocks (j+1) i ++ lows i k,holds j i⟩,total := pre i [K (i+k)],last := lowAt i k}

def batch (j : ℕ) (a : Key) : Group := ⟨j+2,j+1,j,j+2,[],pre j [a]⟩

theorem before (i : ℕ) : prev i < lo i := by
  cases i with
  | zero => exact principal 0
  | succ i => exact Addr.tip_left _ (by omega) _ _

theorem next_low (i k : ℕ) : lowAt i k < ext i (i+k+1) := by
  cases k with
  | zero => exact R5ZFullReadY.delay_gt (by omega)
  | succ k => exact Addr.tip_left _ (by omega) _ _

theorem paid_add (i : ℕ) (h : unit < a) (u : a ≤ D) : add (paid i) [a] = pre i [a] := by
  cases i with
  | zero => exact R5ZStableLineY.reduce_base h []
  | succ i => exact add_pre _ u

theorem paid_diff (i : ℕ) (h : unit < a) (xs : Fees) :
    difference (paid i) (pre i (a::xs)) = a::xs := by
  cases i with
  | zero => exact R5ZStableLineY.diff_base h xs
  | succ i => rw [paid,diff_pre];rfl

theorem paid_lt (i : ℕ) (h : unit < a) (xs : Fees) : paid i < pre i (a::xs) := by
  cases i with
  | zero => exact List.cons_lt_cons_iff.mpr (.inl h)
  | succ i => exact pre_lt _ List.Lex.nil

theorem cheaper (i j : ℕ) (xs : Fees) : pre i [K j] < pre i (D::xs) :=
  pre_lt _ (List.cons_lt_cons_iff.mpr (.inl (top_lt _)))

theorem after_pre (h : i < j) (a : Key) : ∃ xs : Fees, xs ≠ [] ∧ pre j [a] = pre i (D::xs) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from h)
  refine ⟨pre k [a],by simp [pre],?_⟩
  rw [show pre (i+1+k) [a] = pre (i+1) (pre k [a]) by simp [pre,List.replicate_add],pre_step]
end R5ZFullRealY
