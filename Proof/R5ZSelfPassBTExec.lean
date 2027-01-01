import R5ZSelfPassBTKeys
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace R5ZSelfPassBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5ZStableBT R5ZFullBTPair

/-- 单条公用链。在所有实列检查可达性、附件形状、累计次序、无欠额。 -/
def lineOK (x : ℕ) (b : Column) : Bool :=
  let r := priceRow x b
  decide (PhysBT.parent r 0 = some (x-1)) && decide (PhysBT.send r two = some (x-1)) &&
    decide (mark r = none) && decide (Noninc (tokens r))

def chainOK (R : Stack) : Bool := shallow R && R.zipIdx.all (fun u => lineOK (u.2+1) u.1)

/-- 高段全取，移位后末裸确实超界，不触发末降。 -/
def highCopy (x : ℕ) (s : List Key) (R : Stack) : Option Stack := do
  let P := top x s R
  guard (P = R)
  let V := (shift x 1 (forest P)).cols
  let b ← V.getLast?
  guard (b.getLast? = some (x+1,Tree.empty) ∧ s < amount (priceRow (x+1+V.length) b))
  return V

def pushTop (E : Forest) : Option Forest := do
  let [] :: [a] := E.cols | none
  guard (chainOK [a])
  let s ← pureTop 0 [] (forest [a])
  let b := headColumn 0 1 [] s
  let V ← highCopy 0 s [a]
  guard (chainOK (b::V) ∧ pureTop 1 b (forest V) = none)
  return forest ([]::b::V)

def popTop (J : Forest) : Option Forest := do
  let [] :: b :: V := J.cols | none
  let s ← pureTop 0 [] (forest (b::V))
  guard (top 0 s (b::V) = [] ∧ b = headColumn 0 1 [] s)
  let G := project 0 (forest (top 1 s V))
  guard (G ≠ Tree.empty ∧ shift 0 1 G = PhysBT.body 1 V)
  return forest ([]::G.cols)

/-- 静止空高段，或整段单列在直接根付满本次键。无余同胞、无强制补链。 -/
def putFee (x : ℕ) (b : Column) (s : List Key) (R : Stack) : Option Stack := do
  if !(openKey x b R s) || (top x s R).isEmpty then return R
  let [a] := R | none
  guard (bill x s <+: priceRow (x+1) a)
  let V ← highCopy x s R
  let c := History.crown x b s []
  guard (lineOK (x+1) c ∧ V.zipIdx.all (fun u => lineOK (x+2+u.2) u.1))
  return c :: V

/-- 整棵试放相等才删，首旧号投影后重跑正向同一键。 -/
def takeFee (x : ℕ) (b : Column) (s : List Key) (R : Stack) : Option Stack := do
  if !(openKey x b R s) then return R
  let P := top x s R
  let W := bottom x s R
  if W.head? ≠ some (History.crown x b s P) then return R
  guard (P = [])
  let V := top (x+1) s W.tail
  let G := project x (forest V)
  if G ≤ forest P then return R
  guard (shift x 1 G = forest V ∧ putFee x b s G.cols = some R)
  return G.cols

def putMenu (x : ℕ) (b : Column) (R : Stack) : Option Stack :=
  (scanKeys x R).foldr (fun s t => t.bind (putFee x b s)) (some R)

def takeMenu (x : ℕ) (b : Column) (R : Stack) : Option Stack :=
  (scanKeys x R).foldl (fun t s => t.bind (takeFee x b s)) (some R)

/-- 首冠处为整段保护动作，空根仍逐键复核。 -/
def pushGuard (J : Forest) : Option Forest := do
  let [] :: b :: [a] := J.cols | none
  guard (chainOK [b,a])
  let R ← putMenu 1 b [a]
  guard (chainOK (b::R))
  let Y ← putMenu 0 [] (b::R)
  guard (Y = b::R)
  return forest ([]::Y)

def popGuard (J : Forest) : Option Forest := do
  let [] :: b :: R := J.cols | none
  guard (chainOK (b::R))
  let Y ← takeMenu 0 [] (b::R)
  guard (Y = b::R)
  let V ← takeMenu 1 b R
  guard (chainOK (b::V))
  return forest ([]::b::V)

/-- 低门通过后整段高于一裸，没有低同胞。 -/
def pushLow (J : Forest) : Option Forest := do
  let [] :: b :: c :: [a] := J.cols | none
  guard (chainOK [b,c,a])
  guard (lowGate (priceRow 1 b) [] = none ∧ lowGate (priceRow 3 a) (priceRow 2 c) = none)
  let _ ← lowGate (priceRow 2 c) (priceRow 1 b)
  let P := top 2 one [a]
  guard (P = [a])
  return forest ([]::b::c::lowColumn 2 c::(shift 2 1 (forest P)).cols)

def popLow (J : Forest) : Option Forest := do
  let [] :: b :: c :: d :: R := J.cols | none
  let _ ← lowGate (priceRow 2 c) (priceRow 1 b)
  guard (d = lowColumn 2 c)
  let V := top 3 one R
  guard (V ≠ [] ∧ V = (PhysBT.body 3 R).cols ∧ V = R)
  let P := Tree.map (BT.lower 2) (forest V)
  guard (shift 2 1 P = forest V)
  return forest ([]::b::c::P.cols)

/-- 每一遍的候选由实料独立计算。再核对相反方向的同一遍，拒绝超出本分支的形状。 -/
def checked (f g : Forest → Option Forest) (E : Forest) : Option Forest := do
  let J ← f E
  if g J = some E then return J else none

def inflate (E : Forest) : Option Forest := do
  let J ← checked pushTop popTop E
  let K ← checked pushGuard popGuard J
  checked pushLow popLow K

def deflate (J : Forest) : Option Forest := do
  let K ← checked popLow pushLow J
  let L ← checked popGuard pushGuard K
  checked popTop pushTop L

def inflateHead (d : Forest) : Option Forest := do
  let E := decodeHead d
  guard (stable d ∧ encodeHead E = d)
  inflate E

def deflateHead (J : Forest) : Option Forest := do
  let E ← deflate J
  let d := encodeHead E
  guard (stable d ∧ decodeHead d = E)
  return d
end R5ZSelfPassBT
