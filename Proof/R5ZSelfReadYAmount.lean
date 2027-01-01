import R5ZSelfReadYFee
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZSelfReadY
open OmegaY.Normalization.Scale R5Z R5Z.Fee R5Z.Failure.FeeStar R5ZFullReadY

/-- (完整链接, f, t)。先试本列末高在新父上的自由低位，再试未满主点的旧父低接。 -/
def links (i : ℕ) (s : Zone) (r next : List Row) : Option (Bool × ℕ × ℕ) := do
  let (h,m) ← mark r
  let l := base h i
  let f := next.findIdx (fun a => a.1 == l)
  let t := next.findIdx (fun a => decide (h ≤ a.1))
  let same := fun k => (next.take k).all fun a => a.2 == i
  if f < next.length && same (f+1) then
    if t < next.length then
      guard (same t)
      return (true,f,t)
    let a ← issued next l
    return (true,f,next.idxOf a)
  guard (owned r m && !s.full)
  let old := base h m
  let k := r.findIdx (fun a => a.1 == old) + 1
  let (_,p) ← next[k]?
  guard (p < m ∧ owned next i ∧ (next[k-1]?.map Prod.fst = some old) ∧
    ((next.take k).drop 1).all fun a => a.2 == m)
  return (false,0,k)

def reserve (b : Book) (i : ℕ) (h : Addr) (m : ℕ) : Option Fees := do
  let some (j,g,q) := cover b i (base h m) | return []
  let z ← zone b j
  if (atCol b j).getLast? != some (g,q) || z.full || g.deg > h.deg then return [(m,0,0)]
  return []

/-- 末高的两种优先转交。`receiveFrom` 以过滤后的层序号为起点。 -/
def receiveFrom (b : Book) (i start : ℕ) (path : List ℕ) (extra : Option Fees) : Option Fees := do
  let p ← levels b i path
  return p.drop start ++ (← extra)

/-- 无链接时保留暂记费。完整链接覆盖暂记费并做本名上取。
    这里只处理完整、本人收取、其后有行的链接；其余实际链接返回未覆盖。 -/
def linked (b : Book) (i : ℕ) (path : List ℕ) (s : Zone) (h : Addr) (m : ℕ) : Option Fees := do
  let next := atCol b s.stop
  let some (full,_,t) := links i s (atCol b i) next | reserve b i h m
  let (g,q) ← next[t]?
  guard (full ∧ q = i ∧ t+1 < next.length ∧ 0 < g.deg)
  return [(m,cap path.length (liftCost (g.deg-1) (highest path.length)))]

def step (b : Book) (i : ℕ) (path : List ℕ) (next : Option Fees) : Option Fees := do
  let r := atCol b i
  let some (h,m) := mark r | return []
  let s ← zone b i
  if let some k := s.transfer then return ← receiveFrom b (i+1) k path next
  let child := atCol b (i+1)
  if owned r m && s.full && s.effective < h.deg && s.stop == i+1 &&
      sameLow child (base h m) m && owned child i && !plus b i then return ← next
  linked b i path s h m

/-- 按剩余列数从后向前计算，只沿真实转交使用紧后一列的结余。 -/
def amountAt (b : Book) (path : List ℕ) : ℕ → ℕ → Option Fees :=
  Nat.rec (motive := fun _ => ℕ → Option Fees) (fun _ => none)
    (fun _ recAmount i => step b i path (recAmount (i+1)))

def amount (b : Book) (i : ℕ) (path : List ℕ) := amountAt b path (b.length+3-i) i

def receive (b : Book) (i start : ℕ) (path : List ℕ) :=
  receiveFrom b i start path (amount b i path)

variable {b : Book} {i m e k : ℕ} {h : Addr} {s : Zone} {path : List ℕ}

/-- 即使其它饱和条件成立，紧邻的组中途转父先于其它测试。 -/
theorem first (a : (atCol b (i+1)).head? = some (ground,i)) (u : plus b i = false)
    (c : turn (atCol b (i+1)) (base h m) m h.deg = some (e,k)) :
    classify b i h m = some ⟨true,e,some k,i+1⟩ := by simp [classify,a,u,c]

theorem transfer_first (a : mark (atCol b i) = some (h,m)) (z : zone b i = some s)
    (t : s.transfer = some k) (l : i < b.length + 3) :
    amount b i path = receive b (i+1) k path := by
  unfold receive amount
  rw [show b.length+3-i = (b.length+3-(i+1))+1 by omega]
  change step b i path (amountAt b path (b.length+3-(i+1)) (i+1)) = _
  simp [step,a,z,t]

theorem transfer_next (a : mark (atCol b i) = some (h,m)) (z : zone b i = some s)
    (t : s.transfer = none) (l : i < b.length + 3) (o : owned (atCol b i) m = true)
    (p : s.full = true) (d : s.effective < h.deg) (c : s.stop = i+1)
    (v : sameLow (atCol b (i+1)) (base h m) m = true)
    (q : owned (atCol b (i+1)) i = true) (u : plus b i = false) :
    amount b i path = amount b (i+1) path := by
  unfold amount
  rw [show b.length+3-i = (b.length+3-(i+1))+1 by omega]
  change step b i path (amountAt b path (b.length+3-(i+1)) (i+1)) = _
  simp [step,a,z,t,o,p,d,c,v,q,u]

theorem full_link {g : Addr} (f : ℕ) (l : links i s (atCol b i) (atCol b s.stop) = some (true,f,k))
    (v : (atCol b s.stop)[k]? = some (g,i)) (r : k+1 < (atCol b s.stop).length) (p : 0 < g.deg) :
    linked b i path s h m = some [(m,g.deg,0)] := by
  simp [linked,l,v,r,p,liftCost,highest,cap,Nat.sub_add_cancel p]
end R5ZSelfReadY
