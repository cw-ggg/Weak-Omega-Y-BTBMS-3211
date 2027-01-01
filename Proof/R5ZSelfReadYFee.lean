import R5ZFullReadY
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZSelfReadY
open OmegaY.Normalization.Scale
open R5Z R5Z.Fee R5Z.Failure.FeeStar R5ZFullReadY R5ZStableScanY

/-- 仅在底树不退出、公用列连续的区间调用。第一个付款父才可发出。 -/
def issued (r : List Row) (l : Addr) : Option Row := do
  let (_,q) ← r.head?
  issue (r.filter fun a => a.2 == q) l

def cover (b : Book) (i : ℕ) (l : Addr) : Option (ℕ × Row) :=
  (List.range' 3 (i-2)).reverse.findSome? fun j =>
    (issued (atCol b j) l).map (j,·)

theorem covered {b : Book} {i j : ℕ} {l : Addr} {a : Row} :
    cover b i l = some (j,a) ↔
    ∃ u v, (List.range' 3 (i-2)).reverse = u ++ j::v ∧
      issued (atCol b j) l = some a ∧ ∀ k ∈ u, issued (atCol b k) l = none := by
  simp only [cover,List.findSome?_eq_some_iff,Option.map_eq_some_iff,Prod.mk.injEq,
    Option.map_eq_none_iff]
  constructor
  · rintro ⟨u,k,v,e,⟨a',m,rfl,rfl⟩,t⟩;exact ⟨u,v,e,m,t⟩
  rintro ⟨u,v,e,m,t⟩;exact ⟨u,_,v,e,⟨_,m,rfl,rfl⟩,t⟩

/-- 从实组底起检查紧邻同父段。若后面立刻转父，返回最后一次及其索引。 -/
def turn (r : List Row) (l : Addr) (m d : ℕ) : Option (ℕ × ℕ) := do
  let start := r.idxOf (l,m) + 1
  let part := (r.drop start).takeWhile (fun a => a.2 == m)
  let (g,_) ← part.getLast?
  guard (start + part.length < r.length ∧ 0 < g.deg ∧ part.length < d)
  return (g.deg,start+part.length-1)

def mark (r : List Row) : Option Row := r.getLast?.filter (fun a => 0 < a.1.deg)

def owned (r : List Row) (m : ℕ) := (r.head?.map Prod.snd) == some m

def sameLow (r : List Row) (l : Addr) (m : ℕ) : Bool :=
  (mark r).any fun a => decide (a.2 = m ∧ base a.1 m = l)

structure Zone where
  full : Bool
  effective : ℕ
  transfer : Option ℕ
  stop : ℕ

/-- §7.2 按优先级处理前三项。第一次副列需进入私段，交还未覆盖。 -/
def classify (b : Book) (i : ℕ) (h : Addr) (m : ℕ) : Option Zone := do
  let r := atCol b (i+1)
  let l := base h m
  let lowOnly := r.head? == some (ground,i) && !plus b i
  if lowOnly then
    if let some (e,k) := turn r l m h.deg then return ⟨true,e,some k,i+1⟩
  let lastLow := ((r.filter fun a => a.1.deg == 0).getLast?).map Prod.snd
  if plus b i || ((mark r).map Prod.snd == some m && lastLow != some m) then
    return ⟨true,h.deg,none,i+1⟩
  if lowOnly && sameLow r l m && lastLow == some m then
    let (g,_) ← mark r
    guard (1 < g.deg)
    let z := if (atCol b (i+2)).isEmpty then i+2 else i+1
    return ⟨true,g.deg,none,z⟩
  return ⟨false,h.deg,none,i+1⟩

def zone (b : Book) (i : ℕ) : Option Zone := do
  let r := atCol b i
  let some (h,m) := mark r | return ⟨false,0,none,i+1⟩
  if !owned r m then return ⟨false,0,none,i+1⟩
  classify b i h m

/-- 在递增区间里，后代低位若为整词末行，已无紧邻列可借。 -/
def fee (b : Book) (i : ℕ) (last : Bool) (path : List ℕ) (l : Addr) : Option Cost := do
  let some (j,h,m) := cover b i l | return (0,0)
  if i != j && last && (atCol b (i+1)).isEmpty then return (0,0)
  guard (m ∈ path)
  let shape ← zone b j
  let c := if (atCol b j).getLast? != some (h,m) || shape.full then highest (path.idxOf m) else (0,1)
  return liftCost (h.deg-1) c

/-- 在未退出的树内，任意形状、任意实父重取同一主价。 -/
theorem carried {b : Book} {i j m : ℕ} {last : Bool} {path : List ℕ} {h l : Addr} {s : Zone}
    (c : cover b i l = some (j,h,m)) (a : m ∈ path) (z : zone b j = some s)
    (r : (atCol b j).getLast? = some (h,m)) (u : s.full = false)
    (t : i = j ∨ last = false ∨ (atCol b (i+1)).isEmpty = false) :
    fee b i last path l = some (h.deg-1,1) := by
  unfold fee;rw [c];rcases t with t|t|t <;> simp [a,z,r,u,t,liftCost]

theorem exit {b : Book} {i j m : ℕ} {path : List ℕ} {h l : Addr}
    (c : cover b i l = some (j,h,m)) (a : i ≠ j) (e : atCol b (i+1) = []) :
    fee b i true path l = some (0,0) := by simp [fee,c,a,e]

/-- 非末正次在本组底后按有效次数截断。其余低位保留真实付款父。 -/
def levels (b : Book) (i : ℕ) (path : List ℕ) : Option Fees := do
  let r := atCol b i
  let z ← zone b i
  let (h,m) ← r.getLast?
  let ix := r.findIdx (fun a => a.1 == base h m)
  let kept := r.zipIdx.filter fun ⟨a,k⟩ => decide (a.1.deg = 0 ∨
    (k+1 < r.length ∧ (h.deg = 0 ∨ ¬ owned r m ∨ k ≤ ix ∨ (z.full ∧ a.1.deg < z.effective))))
  kept.mapM fun ⟨a,k⟩ => do
    if a.1.deg = 0 then return (a.2,← fee b i (k+1 == r.length) path a.1)
    return (a.2,a.1.deg,0)
end R5ZSelfReadY
