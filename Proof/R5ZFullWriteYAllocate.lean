import R5ZStableLineY
import R5ZYLiftPosition
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace R5ZFullWriteY
open R5Z R5Z.Fee R5Z.Outer R5Z.Failure R5ZStableScanY
open R5ZStableLineY (Key unit leaf base add difference)
open OmegaY.Normalization.Scale Table

/- 价键按双宿主数、尾种类、普通单位数或最高偶头序号字典排序。 -/
abbrev Fees := List Key
abbrev Charge := Lex (ℕ × Key)
abbrev Charges := List Charge

def top (d j : ℕ) : Key := toLex (d,toLex (1,j))

def value : YPacket → Option Key
  | .mk ks v => do
    let ds := ks.takeWhile R5ZStableLineY.bare
    match ks.dropWhile R5ZStableLineY.bare with
    | [] =>
      guard (v.all (· == 1))
      return leaf ds.length v.length
    | [.mk (.even k body []) (.mk [] [])] =>
      guard (v.isEmpty && decide (body = R5ZTipCompress.YSide.encode [1,2,4]))
      return top ds.length (k.val/2)
    | _ => none

def readCost (c : ℕ × YPacket) : Option Charge := do
  return toLex (c.1,← value c.2)

def exponent (a : Key) := (ofLex a).1
def pureFee (a : Key) := decide (a = leaf (exponent a) 0)
def bound (j : ℕ) (a : Key) :=
  if pureFee a ∧ 0 < exponent a then top (exponent a - 1) j else a

def lowEvent (q : ℕ) : Addr → Addr
  | .sky => .sky
  | .tip h p d => if p < q then (h.tip p d).tip q 0 else h.tip q 0

def highEvent (d : ℕ) : Addr → Addr
  | .sky => .sky
  | .tip h q _ => if h ≠ .sky ∧ d = h.deg then h else h.tip q d

structure Holder where
  row : Addr
  before : Fees
  ceiling : Key

structure Axis where
  rows : List (Addr × Fees) := [(ground,[unit]),(secondRow,[unit])]
  holders : List Holder := []

structure Mark where
  low : Addr
  limit : ℕ
  step : ℕ
  owner : ℕ

structure Allocation where
  axis : Axis := {}
  total : Fees := base
  last : Addr := secondRow
  rest : Charges := []
  mark : Option Mark := none
  bridge : Option Mark := none
  grants : Symbol := []

abbrev Path := List (ℕ × Axis)

def save (s : Allocation) (h : Addr) (pay : Fees) : Option Allocation := do
  guard (!pay.isEmpty && decide (s.last < h))
  return {s with axis.rows := s.axis.rows ++ [(h,pay)], total := add s.total pay, last := h}

structure Group where
  u : ℕ
  depth : ℕ
  j : ℕ
  q : ℕ
  later : Charges
  target : Fees

/-- 恰好付清且仍要换父时记整次，否则登记余串和实际承载界。 -/
def positive (g : Group) (l : Addr) (D : ℕ) (s : Allocation) (i : ℕ) : Option Allocation := do
  let t := i+1
  let h := highEvent t l
  if s.total = g.target ∨ h ≤ s.last then return s
  let cap := add s.total [leaf t 0]
  let mark : Mark := ⟨l,D,t,g.q⟩
  if cap < g.target ∨ (cap = g.target ∧ g.later ≠ []) then
    let a ← save s h [leaf t 0]
    let b := if cap = g.target ∧ g.later ≠ [] ∧ g.q = g.u ∧ t < D then some mark else s.bridge
    return {a with bridge := b, axis.holders := a.axis.holders ++ [⟨h,s.total,top i g.depth⟩]}
  let rem := difference s.total g.target
  let first ← rem.head?
  let a ← save s h rem
  return {a with
    rest := rem.map (fun p => toLex (g.j,p)) ++ g.later, mark := some mark,
    axis.holders := a.axis.holders ++ [⟨h,s.total,bound g.depth first⟩]}

def lowPay (g : Group) (s : Allocation) (l : Addr) (limit : Option ℕ) : Option (Allocation × ℕ) := do
  let clip := fun d => min d (limit.getD d)
  if s.last < l then
    let rem := difference s.total g.target
    let a ← rem.head?
    let D := clip (exponent a + if pureFee a then 0 else 1)
    let cross := [top (D-1) g.j]
    let fee := if D = 0 then [unit] else
      if g.target < add s.total cross then rem.take 1 else cross
    return (← save s l fee,D)
  if let some (_,fees) := s.axis.rows.find? (fun v => decide (v.1 = l)) then
    let a ← fees.head?
    return (s,clip (exponent a + 1))
  return (s,limit.getD 0)

/-- `none` 表示自由组。 -/
def visit (g : Group) (s : Allocation) (row : Option (Addr × Fees)) : Option Allocation := do
  if s.total = g.target then return s
  if let some (h,f) := row then
    if h.deg = 0 then
      if h ≤ s.last then return s
      return ← save s h (if g.target < add s.total f then difference s.total g.target else f)
  let l := (row.map (fun r => lowEvent g.q r.1)).getD (bare g.q 0)
  let limit := row.map (fun r => r.1.deg)
  if let some n := limit then
    if highEvent n l ≤ s.last then return s
  let (a,D) ← lowPay g s l limit
  (List.range D).foldlM (positive g l D) a

/-- 同父段只由相邻索引分组。预算为剩余费件数，每组至少消费一件。 -/
def nextGroup (u : ℕ) (path : Path) (next : Charges → Allocation → Option Allocation) :
    Charges → Allocation → Option Allocation
  | [], s => some s
  | c::cs, s => do
    let j := (ofLex c).1
    let (q,parent) ← path[j]?
    let same := fun x : Charge => decide ((ofLex x).1 = j)
    let later := cs.dropWhile same
    let fees := (ofLex c).2 :: (cs.takeWhile same).map (fun x => (ofLex x).2)
    let g : Group := ⟨u,path.length,j,q,later,add s.total fees⟩
    let a : Allocation ← (parent.rows.map some ++ [none]).foldlM (visit g) s
    guard (decide (a.total = g.target))
    let b := if s.last = a.last then a else {a with grants := a.grants ++ [entry q a.last]}
    if b.rest.isEmpty then next later b else return b

def groups (u : ℕ) (path : Path) : ℕ → Charges → Allocation → Option Allocation :=
  Nat.rec (motive := fun _ => Charges → Allocation → Option Allocation)
    (fun cs s => if cs.isEmpty then some s else none) (fun _ => nextGroup u path)

def allocate (u : ℕ) (path : Path) (cs : Charges) := groups u path cs.length cs {}

/-- 同一提升次数下，非空尾须不超过本名最高偶头。 -/
def reuse (u n : ℕ) (path : Path) (cs : Charges) : Option Holder := do
  let (q,parent) ← path.getLast?
  guard (u = q)
  let paid := (cs.filter fun c => decide ((ofLex c).1 = n)).map fun c => (ofLex c).2
  let a ← paid.getLast?
  guard (!pureFee a && decide (a ≤ top (exponent a) n))
  parent.holders.find? fun h => decide (a ≤ h.ceiling ∧ paid = add h.before [a])
end R5ZFullWriteY
