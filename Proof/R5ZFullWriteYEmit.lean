import R5ZFullWriteYAllocate
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 16000
namespace R5ZFullWriteY
open R5Z R5Z.Fee R5Z.Outer R5Z.Failure R5ZStableScanY
open R5ZStableLineY (Key unit leaf add strict)
open OmegaY.Normalization.Scale Table

/-- grants 是按实父逆序给出的 grant，省去每次清为 L 的更早格。 -/
def grant (q : ℕ) (h : Addr) (grants : Symbol) :=
  grants.takeWhile (fun a => decide (q < (ofLex a).1)) ++ [entry q h]

def extra (z q : ℕ) (h : Addr) : Symbol :=
  [entry z ground,entry q (highEvent 1 (lowEvent q h))]

/-- 普通单位尾由 contract 去掉一项。内部最高偶头收缩为一棵空偶头树，
    在第一副列之后写它，末个次行父是 q。 -/
def privateRows (z q : ℕ) (h : Addr) (a : Key) : Option (List Symbol) := do
  let v := ofLex (ofLex a).2
  if v.1 = 0 then
    let n ← R5ZStableLineY.privateRows v.2
    return List.replicate n (extra z q h)
  return [extra z q h,[entry (z+1) ground,entry q secondRow]]

def emit (z q : ℕ) (low : Addr) (a : Key) : Option (List Symbol) := do
  let h := highEvent (exponent a+1) low
  guard (h.deg = exponent a+1)
  return [entry q h] :: (← privateRows z q h a)

def explicitHigh (j : ℕ) (header : Charges) (unbounded : Bool) : List YTree → Option Bool
  | .mk (.odd n cs hs) (.mk ks v) :: _ => do
    if n ≠ j then return false
    let z ← cs.mapM readCost
    let more := !(ks.isEmpty && v.isEmpty)
    if unbounded then
      return decide (header < z) || (decide (header = z) && (!hs.isEmpty || more))
    return decide (header <+: z) && (decide (header.length < z.length) || more)
  | _ => some false

structure Node where
  axis : Axis
  columns : List Symbol

/-- 末低来自早根时，仅接收整树末端的 signal，无外部后继可供复用。 -/
def lastLow (z u : ℕ) (s : Allocation) (hs : List YTree) : Option Node := do
  let (l,fees) ← s.axis.rows.getLast?
  if fees = [unit] then return ⟨s.axis,[s.grants]⟩
  let a ← fees.head?
  guard (!pureFee a && decide ((ofLex (ofLex a).2).1 = 0))
  if l.q = u then
    let h := highEvent (exponent a+1) l
    return ⟨s.axis,grant u h s.grants :: (← privateRows z u h a)⟩
  guard (hs.isEmpty && decide (fees.length = 1))
  return ⟨s.axis,s.grants :: (← emit (z+1) l.q l a)⟩

/-- 承载件存在时，后继轴仅保留第一余费。构造 header 时则取出整笔末高。 -/
def lastHigh (z u j : ℕ) (s : Allocation) (hs : List YTree) (m : Mark) (a : Key) : Option Node := do
  let prior := s.axis.rows.dropLast
  let axis := {s.axis with rows := prior ++ [(s.last,[a])]}
  let early := decide (m.owner = u ∧ m.step < m.limit)
  let row := if early then grant u (highEvent m.limit m.low) s.grants else s.grants
  if early ∧ (a ≠ unit ∨ 1 < s.rest.length) then return ⟨axis,[row]⟩
  if a = unit then
    guard (decide (m.owner ≠ u) || !hs.isEmpty)
    return ⟨axis,[row]⟩
  let ceiling := bound j a
  let paid := prior.foldl (fun t v => add t v.2) []
  let header := (add paid [ceiling]).map fun b => toLex (j,b)
  if ← explicitHigh j header (pureFee a) hs then return ⟨axis,[row]⟩
  guard (s.rest.length = 1)
  guard (pureFee a || decide ((ofLex (ofLex a).2).1 = 0))
  return ⟨axis,row :: (← emit (z+1) z (lowEvent z s.last) ceiling)⟩

def saturated (z u j : ℕ) (s : Allocation) (hs : List YTree) : Option Node := do
  let first ← s.grants.head?
  guard ((ofLex first).1 = u)
  if let some m := s.bridge then
    return ⟨s.axis,[grant u (highEvent m.limit m.low) s.grants]⟩
  if let some c := s.rest.head? then
    lastHigh z u j s hs (← s.mark) (ofLex c).2
  else lastLow z u s hs

/-- 转交者的首个低孩子沿原路径重算。底父 u 不在路径中，所以在 u 只给 L。
    本分支限同名次、无后体、在正次结账的低孩子。 -/
def forwarded (z u : ℕ) (path : Path) : YTree → Option (List Symbol)
  | .mk (.odd n cs []) (.mk [] []) => do
    guard (path.length = n+1)
    let (q,_) ← path.getLast?
    let a ← allocate u path (← cs.mapM readCost)
    guard ((ofLex (← a.grants.head?)).1 = q)
    let mark ← a.mark
    let b := {a with grants := entry u ground :: a.grants}
    let node ← lastHigh z u path.length b [] mark (ofLex (← a.rest.head?)).2
    return node.columns
  | _ => none

/-- 单支高链，允许转交者的一个低孩子。z 是下次空列号，u 从祖先路径取。 -/
def putStep (next : ℕ → Path → YTree → Option (List Symbol)) (z : ℕ) (path : Path) : YTree → Option (List Symbol)
  | .mk (.odd n cs []) (.mk [t] []) => do
    guard (path.length = n+1)
    let (u,_) ← path.getLast?
    let r ← cs.mapM readCost
    guard (reuse u n path r).isNone
    let a ← allocate u path r
    guard a.bridge.isSome
    let node ← saturated z u path.length a []
    return node.columns ++ (← forwarded (z+node.columns.length) z path t)
  | .mk (.odd n cs hs) (.mk [] []) => do
    guard (path.length = n+1)
    let (u,_) ← path.getLast?
    let r ← cs.mapM readCost
    if let some holder := reuse u n path r then
      guard hs.isEmpty
      let a ← (r.filter (fun x => decide ((ofLex x).1 = n))).getLast?
      guard ((ofLex (ofLex (ofLex a).2).2).1 = 0)
      return ← emit z u (lowEvent u holder.row) (ofLex a).2
    let a ← allocate u path r
    let node ← saturated z u path.length a hs
    match hs with
    | [] => return node.columns
    | [t] => return node.columns ++ (← next (z+node.columns.length) (path ++ [(z,node.axis)]) t)
    | _ => none
  | _ => none

def putBudget : ℕ → ℕ → Path → YTree → Option (List Symbol) :=
  Nat.rec (motive := fun _ => ℕ → Path → YTree → Option (List Symbol))
    (fun _ _ _ => none) (fun _ => putStep)

/-- 对应 native.hpp 中 Frame 的深度上限。 -/
def put := putBudget 320

def render (ts : List YTree) : Option (List Symbol) := do
  let [t] := ts | none
  return (← put 3 [(2,{})] t).map strict
end R5ZFullWriteY
