import R5ZFullRealYEmit
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5ZFullRealY
open R5Z R5Z.Fee R5Z.Outer R5Z.Failure R5ZStableScanY
open R5ZStableLineY (Key unit leaf base add difference)
open R5ZFullWriteY R5ZFullWriteY.Reduced
open OmegaY.Normalization.Scale Table
variable {i j k n : ℕ} {a : Key}

theorem paid_all (j : ℕ) (xs : Fees) :
    (((xs.map fun b => toLex (j,b)).filter fun c => decide ((ofLex c).1 = j)).map
      fun c => (ofLex c).2) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.filter_cons,ofLex_toLex,decide_true,if_true,ih]

theorem reject (i j n : ℕ) :
    (holds j i).find? (fun h => decide (I ≤ h.ceiling ∧ pre n [I] = add h.before [I])) = none := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have ne : pre n [I] ≠ add (pre i [K j]) [I] := (no_reuse i j n).symm
    rw [holds_step,List.find?_append,ih];simp [ne]

theorem route_end (j : ℕ) (p : Path) : (route j p).getLast? = some (j+2,axisAt j) := by simp [route]

theorem reuseI (j : ℕ) (p : Path) : reuse (j+2) j (route j p) (charges j I) = none := by
  simp only [reuse,charges,route_end,Option.bind_eq_bind,
    Option.bind_some,guard,if_true,Option.pure_def]
  erw [paid_all]
  rw [show (pre j [I]).getLast? = some I by simp [pre],Option.bind_some]
  simp only [axisAt,reject];simp

theorem reuseD (j : ℕ) (p : Path) : reuse (j+2) j (route j p) (charges j D) = none := by
  simp only [reuse,charges,route_end,Option.bind_eq_bind,
    Option.bind_some,guard,if_true,Option.pure_def]
  erw [paid_all]
  rw [show (pre j [D]).getLast? = some D by simp [pre],Option.bind_some];rfl

theorem put_succ (k : ℕ) : putBudget (k+1) = putStep (putBudget k) := rfl

theorem route_len {p : Path} (h : p.length = j) : (route j p).length = j+1 := by simp [route,h]

theorem putI {p : Path} (h : p.length = j) (k : ℕ) :
    putBudget (k+1) (j+3) (route j p) (child (j+1) j []) = some [own j] := by
  have e := grouped h costI _ (freeI j) rfl (principal j).ne
  have l : lastKey (j+1) j = I := if_neg (lt_irrefl _)
  rw [put_succ,child,empty,putStep]
  simp only [route_len h,guard,if_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some,
    route_end,read_batch,l,reuseI,e,emitI]

theorem putD {p : Path} (h : p.length = j) (k : ℕ) (t : j+1 < n) (hs : List YTree) :
    putBudget (k+1) (j+3) (route j p) (child n j [child n (j+1) hs]) =
      (putBudget k (j+4) (route (j+1) (route j p)) (child n (j+1) hs)).map (own j :: ·) := by
  have lt : secondRow < hi j := Addr.tip_left _ (by omega) _ _
  have e := grouped h costD _ (freeD j) rfl lt.ne
  have l : lastKey n j = D := if_pos t
  rw [put_succ,child,empty,putStep]
  simp only [route_len h,guard,if_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some,
    route_end,read_batch,l,reuseD,e,emitD]
  change ((putBudget k (j+4) (route (j+1) (route j p)) (child n (j+1) hs)).bind
    (fun a => some (own j :: a))) = _
  cases putBudget k (j+4) (route (j+1) (route j p)) (child n (j+1) hs) <;> rfl

open R5ZFullReadY (tower tower_succ forestY)

theorem put_exact {p : Path} (h : p.length = j) (m : ℕ) (e : j+(k+1) = n) :
    putBudget m (j+3) (route j p) (child n j (tower [] [1] n k (j+1))) =
      if k+1 ≤ m then some ((List.range' j (k+1)).map own) else none := by
  induction k generalizing j m p with
  | zero =>
    subst n
    cases m with
    | zero => rfl
    | succ m => rw [if_pos (by omega : 1 ≤ m+1)];exact putI h m
  | succ k ih =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [tower_succ]
      change putBudget (m+1) _ _ (child n j [child n (j+1) _]) = _
      rw [putD h m (by omega),ih (route_len h) m (by omega),List.range'_succ (n:=k+1)]
      simp only [Nat.succ_le_succ_iff]
      split <;> rfl

def renderBudget (m : ℕ) (ts : List YTree) : Option (List Symbol) := do
  let [t] := ts | none
  return (← putBudget m 3 [(2,{})] t).map R5ZStableLineY.strict

def writeBudget (m : ℕ) (ts : List YTree) : Option Y := do
  let rs ← renderBudget m ts
  let g ← fill rs
  return (LetterRun.decode g).drop 2

theorem render_exact (h : 1 ≤ n) (m : ℕ) : renderBudget m (forestY n) =
    if n ≤ m then some ((List.range n).map own) else none := by
  cases n with
  | zero => omega
  | succ n =>
    have a := put_exact (p:=[]) (j:=0) (k:=n) (n:=n+1) rfl m (Nat.zero_add _)
    rw [← List.range_eq_range'] at a
    rw [forestY,tower_succ,renderBudget]
    change ((putBudget m 3 (route 0 []) (child (n+1) 0 (tower [] [1] (n+1) n 1))).bind
      (fun rs => some (rs.map R5ZStableLineY.strict))) = _
    rw [a];split
    · simp only [Option.bind_some,List.map_map]
      rfl
    rfl
end R5ZFullRealY
