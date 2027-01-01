import R5ZSelfReadYAmount
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZSelfReadY
open R5Z R5Z.Fee R5Z.Failure.FeeStar R5ZStableScanY R5ZStableEntryY R5ZZoneYRun
open R5ZFullReadY (Book Fees book atCol packFees)
open R5Series.Figure.Affine (num)

/-- 取实际 B 行的付款父，截到包含这个父的最短前缀。 -/
def names (r : List Row) (path : List ℕ) : Option (List ℕ) := do
  let (g,q) ← r[1]?
  guard (g = secondRow ∧ q ∈ path)
  return path.take (path.idxOf q + 1)

theorem truncate {r : List Row} {path tail : List ℕ} {q : ℕ}
    (a : r[1]? = some (secondRow,q)) (n : q ∉ path) :
    names r (path ++ q::tail) = some (path ++ [q]) := by
  simp [names,a,List.idxOf_append_of_notMem n,List.take_append]

/-- 每一底树到达词尾。检查全部列，包括转交或在末次合入的列。 -/
def chain (y : Y) (b : Book) : Bool :=
  (List.range' 3 (y.length-3)).all fun i =>
    let r := atCol b i
    decide (ystop y i = y.length ∧ num y (i-1) + 1 < num y i ∧
      r.head? = some (ground,i-1) ∧ publicRow ∈ r.map Prod.fst)

def charges (b : Book) (i : ℕ) (path : List ℕ) := do
  packFees path (← receive b i 2 path)

def node (b : Book) (i : ℕ) (path : List ℕ)
    (below : ℕ → List ℕ → Option YPacket) : Option YTree := do
  let t ← names (atCol b i) path
  let cs ← charges b i t
  let z ← zone b i
  let p ← below z.stop (t ++ [i])
  return charged (t.length-1) cs p

def packet (b : Book) (endIdx : ℕ) : ℕ → ℕ → List ℕ → Option YPacket :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → Option YPacket)
    (fun i _ => if i = endIdx then some empty else none)
    (fun _ recPacket i path => do
      if i = endIdx then return empty
      let t ← node b i path recPacket
      return .mk [t] [])

def readBook (y : Y) (b : Book) : Option (List YTree) := do
  guard (y.take 3 = [1,2,4] ∧ chain y b)
  let .mk ts v ← packet b y.length (y.length-3) 3 [2]
  guard (v.isEmpty ∧ ts.all fun t => grade t == 1)
  return ts

def read (w : Y) := readBook (fullHead w) (book (fullHead w))

theorem node_spec {b : Book} {i : ℕ} {path t : List ℕ} {cs : List (ℕ × YPacket)}
    {z : Zone} {p : YPacket} {below : ℕ → List ℕ → Option YPacket}
    (n : names (atCol b i) path = some t) (c : charges b i t = some cs)
    (u : zone b i = some z) (k : below z.stop (t ++ [i]) = some p) :
    ∃ v, node b i path below = some v ∧ grade v = 2*(t.length-1)+1 ∧
      join v = some (t.length-1,cs,p) := by
  exact ⟨charged (t.length-1) cs p,by simp [node,n,c,u,k],split_back _ _ _⟩
end R5ZSelfReadY
