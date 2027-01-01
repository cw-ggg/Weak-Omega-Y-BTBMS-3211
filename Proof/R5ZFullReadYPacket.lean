import R5ZFullReadYPrice
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace R5ZFullReadY
open OmegaY.Normalization.Scale
open R5Z R5Z.Fee R5Z.OY R5Z.Failure R5Z.Failure.FeeStar R5ZStableScanY R5ZStableEntryY
open R5Series.Figure.Affine (num)
open R5ZZoneYRun R5ZYLiftPosition

def book (y : Y) : Book := (List.range' 3 (y.length-3)).map (eventsAt y)

/-- 只进入直接底父兼次行父、各行同父、公用高且以本名结尾的整棵区间。
每轮确认区间、路径、跳过两行；不合条件则交还未覆盖。 -/
def child (y : Y) (b : Book) (i endIdx : ℕ) (path : List ℕ)
    (below : ℕ → List ℕ → Option YPacket) : Option YTree := do
  let q ← path.getLast?
  let r := atCol b i
  let (h,_) ← r.getLast?
  guard (q+1 = i ∧ ystop y i = endIdx ∧ num y q + 1 < num y i)
  guard (r.take 2 = [(ground,q),(secondRow,q)] ∧ r.all (fun a => a.2 == q) ∧
    (publicRow,q) ∈ r ∧ h.q = q)
  let cs ← packFees path (← receive b i 2 path)
  let p ← below (← stop i b) (path ++ [i])
  return charged (path.length-1) cs p

def packet (y : Y) (b : Book) (endIdx : ℕ) : ℕ → ℕ → List ℕ → Option YPacket :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → Option YPacket)
    (fun i _ => if i = endIdx then some empty else none)
    (fun _ recPacket i path => do
      if i = endIdx then return empty
      let t ← child y b i endIdx path recPacket
      return .mk [t] [])

def readBook (y : Y) (b : Book) : Option (List YTree) := do
  guard (y.take 3 = [1,2,4])
  let .mk ts v ← packet y b y.length (y.length-3) 3 [2]
  guard (v.isEmpty ∧ ts.all fun t => grade t == 1)
  return ts

def read (w : Y) : Option (List YTree) := readBook (fullHead w) (book (fullHead w))

def sampleBook (p : Bool) := [headRows,lastRows p]

theorem book_eq (p : Bool) : book (fullHead (block p.toNat)) = sampleBook p := by
  obtain ⟨a,b⟩ := pair_rows p
  change [eventsAt _ 3, eventsAt _ 4] = _
  rw [a,b];rfl

theorem raw (p : Bool) :
    let b := sampleBook p
    plus b 3 = true ∧ stop 3 b = some 4 ∧ plus b 4 = false ∧ stop 4 b = some 5 ∧
    link (R5ZYLiftPosition.extra 2) 3 (lastRows p) = some (3,4) ∧
    amount b 3 [2] headRows = some [(2,1,0)] ∧
    amount b 4 [2,3] (lastRows p) = some [] ∧
    receive b 3 2 [2] = some [(2,highest 0),(2,1,0)] ∧
    receive b 4 2 [2,3] = some [(3,highest 0),(3,highest 1),(3,1,0),(3,0,p.toNat)] := by
  cases p <;> decide +kernel

def inner (p : Bool) : YTree :=
  .mk (.odd 1 [(1,up (1,0)),(1,up (0,p.toNat))] []) empty

def tree (p : Bool) : YTree := .mk (.odd 0 [(0,up (1,0))] [inner p]) empty

theorem actual (p : Bool) : read (block p.toNat) = some [tree p] := by
  rw [read,book_eq];cases p <;> rfl

theorem real (p : Bool) :
    R5Z.LetterRun.entry (sourceAt p.toNat) = [block p.toNat] ∧
    R5ZHeadWF.yFace.Fin (block p.toNat) ∧ R5ZStableY.stable (block p.toNat) = true ∧
    read (block p.toNat) = some [tree p] := by
  rw [←point_word];exact ⟨(actual_entry p).2.1,(actual_head p).2.1,(actual_head p).2.2,actual p⟩
end R5ZFullReadY
