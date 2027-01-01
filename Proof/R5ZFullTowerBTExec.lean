import R5ZFullTowerBTPass
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZFullTowerBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5ZStableBT R5ZStableCrownBT
open R5ZFullPairRank (pair row endSlot target headB)
open R5ZFullBTPair (D I pure_key last_key d_pos d_deg is_pure smaller)
variable {q m n k i : ℕ} {A B T : Stack} {b c : Column} {s : List Key}

/-- 分支内无末降和压制，逐根重算纯口、取高、插冠及升号。 -/
def upLoop (fuel q : ℕ) (b : Column) (R : Stack) : Option Stack :=
  Nat.rec (motive := fun _ => ℕ → Column → Stack → Option Stack)
    (fun _ _ _ => none)
    (fun _ next x c T =>
      match pureTop x c (forest T) with
      | none => some T
      | some s =>
        let lead := headColumn x (x+1) c s
        let V := shift x 1 (forest (top x s T))
        (next (x+1) lead V.cols).map (lead :: ·)) fuel q b R

/-- 子层恢复后，核对首冠、复算投影和正移，恰好切去整段。 -/
def pop (x : ℕ) (b : Column) (T : Stack) : Option Stack :=
  match pureTop x b (forest T) with
  | none => some T
  | some s =>
    let G := project x (forest (top (x+1) s T.tail))
    if top x s T = [] ∧ T.head? = some (headColumn x (x+1) b s) ∧ G ≠ Tree.empty ∧
        shift x 1 G = PhysBT.body (x+1) T.tail then some G.cols else none

def downLoop (q : ℕ) (b : Column) (T : Stack) : Option Stack :=
  T.foldr (fun c next x a => do
    let U ← next (x+1) c
    pop x a (c::U)) (fun _ _ => some []) q b

theorem up_step (m q : ℕ) (b : Column) (R : Stack) : upLoop (m+1) q b R =
    match pureTop q b (forest R) with
    | none => some R
    | some s =>
      let lead := headColumn q (q+1) b s
      let V := shift q 1 (forest (top q s R))
      (upLoop m (q+1) lead V.cols).map (lead :: ·) := rfl

theorem up_eq (l : q+m = k+1) :
    upLoop (m+1) q (base q) [row q k true] = some (rows q m) := by
  induction m generalizing q with
  | zero =>
    rw [Nat.add_zero] at l;subst q
    rw [up_step,last_gate,rows_zero,Nat.add_sub_cancel]
  | succ m ih =>
    have h : q ≤ k := by omega
    rw [up_step,insert_gate h]
    simp only [cap_head,top_end h,shifted,Tree.cols,← base_next,ih (q:=q+1) (by omega),
      Option.map_some,rows_succ]

theorem pop_eq (h : q ≤ k) :
    pop q (base q) [cap q,row (q+1) k true] = some [row q k true] := by
  rw [pop,again]
  simp only [stop_cap le_rfl,cap_head,List.head?_cons,List.tail_cons,high_again h,body_end_row]
  rw [← shifted,project_shift,shifted]
  simp [forest,Tree.empty,Tree.cols]

theorem down_step (q : ℕ) (b c : Column) (T : Stack) :
    downLoop q b (c::T) = (downLoop (q+1) c T).bind (fun U => pop q b (c::U)) := rfl

theorem down_eq (l : q+m = k+1) : downLoop q (base q) (rows q m) = some [row q k true] := by
  induction m generalizing q with
  | zero =>
    rw [Nat.add_zero] at l;subst q
    rw [rows_zero,Nat.add_sub_cancel,down_step]
    change pop _ _ _ = _
    rw [pop,last_gate]
  | succ m ih =>
    rw [rows_succ,down_step,← base_next,ih (q:=q+1) (by omega),Option.bind_some,base_next]
    exact pop_eq (by omega)

/-- 以实槽数或实列数确定分支，随后复查全部父号和附高。 -/
def rawIndex (E : Forest) : Option ℕ :=
  let k := (E.cols[1]?.getD []).length - 2
  if E = target k true then some k else none

def tableIndex (J : Forest) : Option ℕ :=
  let k := J.cols.length - 3
  if J = table k then some k else none

def fromTail (T : Stack) : Forest := forest ([]::T)

def inflate (E : Forest) : Option Forest := do
  let k ← rawIndex E
  return fromTail (← upLoop (k+2) 0 [] E.cols.tail)

def deflate (J : Forest) : Option Forest := do
  let _ ← tableIndex J
  return fromTail (← downLoop 0 [] J.cols.tail)

variable {E J : Forest}

theorem raw_iff : rawIndex E = some k ↔ E = target k true := by
  constructor
  · unfold rawIndex;dsimp only;split
    · next h => intro a;cases a;exact h
    intro a;contradiction
  rintro rfl
  have l : (row 0 k true).length = k+2 := by simp [R5ZFullPairRank.row]
  change (if target k true = target ((row 0 k true).length - 2) true
    then some ((row 0 k true).length - 2) else none) = _
  rw [l,Nat.add_sub_cancel,if_pos rfl]

theorem table_iff : tableIndex J = some k ↔ J = table k := by
  constructor
  · unfold tableIndex;dsimp only;split
    · next h => intro a;cases a;exact h
    intro a;contradiction
  rintro rfl
  have l : (table k).cols.length = k+3 := by rw [table,Tree.cols,List.length_cons,rows_len]
  rw [tableIndex,l,Nat.add_sub_cancel,if_pos rfl]

theorem inflate_target (k : ℕ) : inflate (target k true) = some (table k) := by
  rw [inflate,raw_iff.mpr (rfl : target k true = target k true)]
  change (upLoop (k+2) 0 (base 0) [row 0 k true]).bind _ = _
  rw [up_eq (k:=k) (by omega)];rfl

theorem deflate_table (k : ℕ) : deflate (table k) = some (target k true) := by
  rw [deflate,table_iff.mpr (rfl : table k = table k)]
  change (downLoop 0 (base 0) (rows 0 (k+1))).bind _ = _
  rw [down_eq (k:=k) (by omega)];rfl
end R5ZFullTowerBT
