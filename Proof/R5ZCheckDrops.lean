import R5ZCheckShortcut

/-!
`M[d][n]`（d,n ≥ 1）的显式整数公式。验证严格下降标记和读回，
接通 `Chain.standard`。未预设此显式词已在弱生成域内。
-/
set_option maxHeartbeats 1200000
namespace R5ZCheck.Drops

def scan (xs : List ℕ) (prev i : ℕ) : List (ℕ × ℕ) :=
  xs.foldr (fun x tail a j =>
    if x < a then (j,x) :: tail x (j+1) else tail x (j+1)) (fun _ _ => []) prev i

theorem scan_cons (x : ℕ) (xs : List ℕ) (prev i : ℕ) : scan (x :: xs) prev i =
    if x < prev then (i,x) :: scan xs x (i+1) else scan xs x (i+1) := rfl

/-- `n` 次有公差的三位组，`off` 为本组初始偏移。 -/
def series (a b c inc n off : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ more h => (a+h) :: (b+h) :: (c+h) :: more (h+inc)) n off

/-- 非降三元组的最后一项和计数同时进入扫描余项。 -/
theorem scan_series {a b c inc : ℕ} (ab : a ≤ b) (bc : b ≤ c) (ca : c ≤ a+inc)
    (n off prev i : ℕ) (before : prev ≤ a+off) (tail : List ℕ) :
    scan (series a b c inc (n+1) off ++ tail) prev i =
      scan tail (c+off+n*inc) (i+3*(n+1)) := by
  induction n generalizing off prev i with
  | zero =>
    change scan ((a+off) :: (b+off) :: (c+off) :: tail) prev i = _
    rw [scan_cons,if_neg (by omega),scan_cons,if_neg (by omega),scan_cons,if_neg (by omega)]
    simp
  | succ n ih =>
    change scan ((a+off) :: (b+off) :: (c+off) :: (series a b c inc (n+1) (off+inc) ++ tail)) prev i = _
    rw [scan_cons,if_neg (by omega),scan_cons,if_neg (by omega),scan_cons,if_neg (by omega)]
    rw [ih _ _ _ (by omega),Nat.succ_mul n inc]
    congr 1 <;> omega

/-- d = r+1，n = s+1。 -/
def crown (t : ℕ) := 1+(t+1)*(t+2)*(t+6)/6

def coeff (r a b c d e f g : ℕ) :=
  a + b*r + c*r.choose 2 + d*r.choose 3 + e*r.choose 4 + f*r.choose 5 + g*r.choose 6

def P (r : ℕ) := coeff r 48 99 140 132 79 27 4
def Q (r : ℕ) := coeff r 20 57 102 113 75 27 4
def M (r : ℕ) := r+6
def G (r : ℕ) := crown (r+1)
def H (r : ℕ) := crown (r+2)
def A (r : ℕ) := G r + 2*(r+1)+6
def V (r : ℕ) := M r + 2*H r - 2*(r+1)
def C (r : ℕ) := A r + 2*P r - 2*(r+1)
def W (r : ℕ) := V r - 2
def S (r : ℕ) := C r - (r+5)
def U (r s : ℕ) := C r + s*S r + G r

def word (r s : ℕ) : List ℕ :=
  [1,r+4,H r,H r+1,2] ++
    (series (M r) (M r+H r) (V r) (W r) (s+1) 0 ++
    ((V r+s*W r+2) :: (r+5) ::
    (series (A r) (A r+P r) (C r) (S r) (s+1) 0 ++
    [U r s,U r s+Q r,U r s+2*Q r-3*r,U r s+2*Q r-3*r+G r+1])))

theorem crown_ge (t : ℕ) : 2*t+3 ≤ crown t := by
  have h : (t+1)*2*6 ≤ (t+1)*(t+2)*(t+6) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  unfold crown
  omega

theorem marks (r s : ℕ) : scan (word r s) 0 0 = [(4,2),(3*s+9,r+5)] := by
  have h : 2*(r+2)+3 ≤ H r := crown_ge _
  have p : 2*(r+1) ≤ P r := by unfold P coeff;omega
  have q : 3*r ≤ Q r := by unfold Q coeff;omega
  have a : r+5 ≤ A r := by unfold A;omega
  have m : M r = r+6 := rfl
  have v : V r = M r + 2*H r - 2*(r+1) := rfl
  have w : W r = V r - 2 := rfl
  have c : C r = A r + 2*P r - 2*(r+1) := rfl
  have j : S r = C r - (r+5) := rfl
  have l : U r s = C r + s*S r + G r := rfl
  simp only [word,List.cons_append,List.nil_append]
  rw [scan_cons,if_neg (by omega),scan_cons,if_neg (by omega),scan_cons,if_neg (by omega),
    scan_cons,if_neg (by omega),scan_cons,if_pos (by omega)]
  rw [scan_series (by omega) (by omega) (by omega) _ _ _ _ (by omega)]
  rw [scan_cons,if_neg (by omega),scan_cons,if_pos (by omega)]
  rw [scan_series (by omega) (by omega) (by omega) _ _ _ _ (by omega)]
  rw [scan_cons,if_neg (by omega),scan_cons,if_neg (by omega),scan_cons,if_neg (by omega),
    scan_cons,if_neg (by omega)]
  change [(4,2),(_,r+5)] = _
  simp
  omega

def parameters (xs : List ℕ) : ℕ × ℕ :=
  match scan xs 0 0 with
  | [_,(j,t)] => (t-5,(j-4-2)/3-1)
  | _ => (0,0)

theorem extracted (r s : ℕ) : parameters (word r s) = (r,s) := by
  rw [parameters,marks]
  simp only [Nat.add_sub_cancel,Prod.mk.injEq,true_and]
  omega

def readY (xs : List ℕ) : Option (ℕ × ℕ) :=
  let p := parameters xs
  if word p.1 p.2 = xs then some p else none

theorem readY_iff (xs : List ℕ) (r s : ℕ) : readY xs = some (r,s) ↔ word r s = xs := by
  constructor
  · simp only [readY]
    split
    · next h => intro a; rw [Option.some.inj a] at h;exact h
    simp
  rintro rfl
  simp [readY,extracted]

open R5ZCheck.Chain R5ZCheck.Shortcut
open R5WReselectReview (point)

def plan (r s : ℕ) : Plan := ([(r+2,s+1)],r+1)

theorem legal (r s : ℕ) : Legal (plan r s).1 (plan r s).2 := by
  simp [plan,Legal]

def toB (xs : List ℕ) : Option Tiers :=
  (readY xs).map fun p => compact (plan p.1 p.2)

def toY (t : Tiers) : Option (List ℕ) := do
  let ([(d,n)],e) ← readBT t | none
  if d = e+1 then some (word (e-1) (n-1)) else none

theorem inverse (r s : ℕ) :
    toB (word r s) = some (compact (plan r s)) ∧
      toY (compact (plan r s)) = some (word r s) := by
  constructor
  · rw [toB,(readY_iff _ r s).mpr rfl];rfl
  · rw [toY,(readBT_iff _ (plan r s)).mpr ⟨legal r s,rfl⟩];simp [plan]

theorem sound {xs : List ℕ} {t : Tiers} (h : toB xs = some t) :
    toY t = some xs ∧ ∃ r s, xs = word r s ∧ t = compact (plan r s) ∧
      ∃ x : BTBMS.Forest, Materializes t x ∧ BTBMS.IsStd x ∧ x < point.val ∧
      R5TriProbe.follow point.val [r+1,s+1] = some x := by
  obtain ⟨⟨r,s⟩,a,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain rfl := (readY_iff _ _ _).mp a
  obtain ⟨x,b,_,f,l,u⟩ := native ((readBT_iff _ _).mpr ⟨legal r s,rfl⟩)
  refine ⟨(inverse r s).2, r,s,rfl,rfl, x,b,l,u,?_⟩
  have path' : path (plan r s).1 (plan r s).2 = [r+1,s+1] := by
    simp [plan,path]
  rw [path'] at f; exact f

end R5ZCheck.Drops
