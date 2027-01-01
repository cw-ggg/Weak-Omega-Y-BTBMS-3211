import R5ZFullReadYRows
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZFullReadY
open OmegaY.Normalization.Scale
open R5Z R5Z.Fee R5Z.OY R5Z.Failure R5Z.Failure.FeeStar R5ZStableScanY R5ZStableEntryY

/-- 在整条紧前父链上，列 i 的首付款父为 i-1。每个 low 的发出列只能是 low.q+1。 -/
abbrev Book := List (List Row)

def atCol (b : Book) (i : ℕ) : List Row := if i < 3 then [] else b[i-3]?.getD []

def base (h : Addr) (i : ℕ) := if h.q < i then h.tip i 0 else match h with
  | .sky => .sky
  | .tip H _ _ => H.tip i 0

theorem base_eq (h : Addr) (i : ℕ) : base h i = Fee.low h i := rfl

def issue (r : List Row) (l : Addr) : Option Row :=
  r.reverse.find? fun e => decide (0 < e.1.deg ∧ base e.1 e.2 = l)

/-- 只在无私段或满价的分支使用。尾码 0 为空，1 为单位，j+2 为第 j 名的最小双裸头。 -/
abbrev Cost := ℕ × ℕ
abbrev Fees := List (ℕ × Cost)

def highest (j : ℕ) : Cost := (0,j+2)
def liftCost (d : ℕ) (c : Cost) : Cost := (c.1+d,c.2)

def material (c : Cost) : Option YPacket :=
  match c.2 with
  | 0 => some (up (c.1,0))
  | 1 => some (up (c.1,1))
  | j+2 =>
    if h : 2*j < R5ZTipStruct.doubleHost then
      let k : R5ZTipStruct.Grade := ⟨2*j,by omega,h.ne⟩
      let tree : YTree := .mk (.even k (R5ZTipCompress.YSide.encode [1,2,4]) []) empty
      some (.mk (List.replicate c.1 (plain []) ++ [tree]) [])
    else none

def less (a b : Cost) : Bool := decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

/-- 紧前父已到 B 时有效末次仍为 D，切口为下一列。末列没有私段。 -/
def plus (b : Book) (i : ℕ) : Bool :=
  (atCol b (i+1)).any fun a => decide (a.2 = i ∧ secondRow ≤ a.1)

def stop (i : ℕ) (b : Book) : Option ℕ :=
  if (atCol b (i+1)).isEmpty || plus b i then some (i+1) else none

/-- 严格递增的单链没有退出后借价。complete 和满价都取 K，末列主价取 J。 -/
def price (b : Book) (path : List ℕ) (l : Addr) : Option Cost := do
  let i := l.q + 1
  let r := atCol b i
  let some (h,q) := issue r l | return (0,0)
  guard (q ∈ path)
  let c := if r.getLast? != some (h,q) || plus b i then highest (path.idxOf q) else (0,1)
  return liftCost (h.deg-1) c

/-- 对自身末组，e=D 时只去掉末高。无子树时主价内所有非末正次也隐去。 -/
def entries (b : Book) (i : ℕ) (path : List ℕ) (r : List Row) : Option Fees := do
  let (h,m) ← r.getLast?
  let kept := r.filter fun a => decide (a.1.deg = 0 ∨
    (a.1 ≠ h ∧ (h.deg = 0 ∨ a.1 ≤ base h m ∨ plus b i)))
  kept.mapM fun a => do
    if a.1.deg = 0 then return (a.2,← price b path a.1)
    return (a.2,a.1.deg,0)

/-- 真实 links 的 full、own、post 情形。找出 f 和 t，并要求确有其后的事件。 -/
def link (h : Addr) (i : ℕ) (r : List Row) : Option (ℕ × ℕ) := do
  let f := r.findIdx fun a => decide (a.1 = base h i)
  let t := r.findIdx fun a => decide (h ≤ a.1)
  guard (f < r.length ∧ t+1 < r.length ∧ (r.take (max (f+1) (t+1))).all (fun a => a.2 == i))
  return (f,t)

def cap (j : ℕ) (c : Cost) := if c.2 ≥ (highest j).2 then (c.1+1,0) else c

def amount (b : Book) (i : ℕ) (path : List ℕ) (r : List Row) : Option Fees := do
  let (h,m) ← r.getLast?
  if h.deg = 0 then return []
  let z ← stop i b
  let next := atCol b z
  if next.isEmpty then return []
  let (_,t) ← link h i next
  let (g,_) ← next[t]?
  guard (0 < g.deg)
  return [(m,cap path.length (liftCost (g.deg-1) (highest path.length)))]

def receive (b : Book) (i start : ℕ) (path : List ℕ) : Option Fees := do
  let r := atCol b i
  let l ← entries b i path r
  let a ← amount b i path r
  return l.drop start ++ a

def packFees (path : List ℕ) (fees : Fees) : Option (List (ℕ × YPacket)) := do
  let ranked ← fees.mapM fun a => do
    guard (a.1 ∈ path)
    return (path.idxOf a.1,a.2)
  (group Prod.fst (fun a b => less a.2 b.2) ranked).mapM fun a => do
    return (a.1,← material a.2)
end R5ZFullReadY
