import R5ZFullRealY
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace R5ZSelfWriteY
open R5Z R5Z.Fee R5Z.Outer R5Z.Failure R5ZStableScanY
open R5ZStableLineY (Key unit strict)
open R5ZFullWriteY
open OmegaY.Normalization.Scale Table

/-- 末低位未在底父发出时，保存原地址和单件费用。 -/
structure Signal where
  low : Addr
  cost : Key

def Signal.high (a : Signal) := highEvent (exponent a.cost + 1) a.low

/-- 比较下一列的严格记录。首键相同时，有第二条记录也严格更大。 -/
def covered (a : Signal) : Symbol → Bool
  | [] => false
  | h :: t =>
    let p := (ofLex h).1
    let v := (ofLex h).2
    decide (a.low.q < p ∨ a.low.q = p ∧ (a.high < v ∨ a.high = v ∧ t ≠ []))

theorem covered_later (a : Signal) {p : ℕ} (h : a.low.q < p) (v : Addr) (rs : Symbol) :
    covered a (entry p v :: rs) = true := by simp [covered,entry,h]

theorem covered_same (a : Signal) (v : Addr) (rs : Symbol) :
    covered a (entry a.low.q v :: rs) = true ↔ a.high < v ∨ a.high = v ∧ rs ≠ [] := by
  simp [covered,entry]

/-- 只接受确定被紧后列覆盖的内位信号。末尾无后继时直接调用发出器。 -/
def settle (z : ℕ) (a : Signal) : List Symbol → Option (List Symbol)
  | [] => (emit z a.low.q a.low a.cost).map (List.map strict)
  | r :: rs => if covered a r then some (r :: rs) else none

theorem settle_later (z : ℕ) (a : Signal) {p : ℕ} (h : a.low.q < p)
    (v : Addr) (rs : Symbol) (tail : List Symbol) :
    settle z a ((entry p v :: rs) :: tail) = some ((entry p v :: rs) :: tail) := by
  rw [settle,covered_later a h,if_pos rfl]

structure Output where
  axis : Axis
  cols : List Symbol
  pending : Option Signal := none

/-- 直接底父未入次行链时，首授权以前还要在该父留下 L。 -/
def retain (u : ℕ) (s : Allocation) : Option Allocation := do
  let first ← s.grants.head?
  let q := (ofLex first).1
  guard (q ≤ u)
  if q = u then return s
  return {s with grants := entry u ground :: s.grants}

/-- 只在旧父的末低正价处延迟。其它结账沿用逐行写出器。 -/
def issue (z u j : ℕ) (s : Allocation) (hs : List YTree) : Option Output := do
  let b ← retain u s
  if b.bridge.isNone && b.rest.isEmpty then
    let (l,fees) ← b.axis.rows.getLast?
    if l.q ≠ u ∧ fees ≠ [unit] then
      let [a] := fees | none
      guard (l.q < u ∧ l.deg = 0 ∧ pureFee a = false ∧ (ofLex (ofLex a).2).1 = 0)
      return ⟨b.axis,[b.grants],some ⟨l,a⟩⟩
  let c ← saturated z u j b hs
  return ⟨c.axis,c.columns,none⟩

abbrev Run := ℕ → ℕ → Path → List YTree → Option (List Symbol)

/-- 单支奇头。高孩子追加新轴，低孩子仍用截短后的旧路径。 -/
def node (next : Run) (z u : ℕ) (anc : Path) : YTree → Option (List Symbol)
  | .mk (.odd n cs hs) (.mk ls []) => do
    guard (n < anc.length ∧ (hs.isEmpty ∨ ls.isEmpty))
    let path := anc.take (n+1)
    let r ← cs.mapM readCost
    guard (reuse u n path r).isNone
    let s ← allocate u path r
    guard s.bridge.isNone
    let b ← issue z u path.length s hs
    let start := z + b.cols.length
    let high ← next start z (path ++ [(z,b.axis)]) hs
    let low ← next (start + high.length) z path ls
    let rest := high ++ low
    let tail ← match b.pending with
      | none => some rest
      | some a => settle start a rest
    return b.cols.map strict ++ tail
  | _ => none

/-- 单支材料没有外部同胞。 -/
def step (next : Run) (z u : ℕ) (anc : Path) : List YTree → Option (List Symbol)
  | [] => some []
  | [t] => node next z u anc t
  | _ => none

def run : ℕ → Run := Nat.rec (motive := fun _ => Run)
  (fun _ _ _ ts => if ts.isEmpty then some [] else none) (fun _ => step)

theorem run_succ (k : ℕ) : run (k+1) = step (run k) := rfl

theorem run_empty (k z u : ℕ) (p : Path) : run k z u p [] = some [] := by cases k <;> rfl

def renderBudget (k : ℕ) (ts : List YTree) := run k 3 2 [(2,{})] ts

def writeBudget (k : ℕ) (ts : List YTree) : Option Y := do
  let rs ← renderBudget k ts
  let g ← fill rs
  return (LetterRun.decode g).drop 2

def render := renderBudget 320
def writeY := writeBudget 320
end R5ZSelfWriteY
