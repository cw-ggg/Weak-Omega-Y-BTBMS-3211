import R5ZStableLineYRows
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZStableLineY
open R5Z R5Z.Outer R5Z.OY R5Z.Fee R5Z.Failure R5ZStableScanY
open R5ZStableEntryY (level copyRow)
open OmegaY.Normalization Scale Table

/-- 本域补表后只有父 0,1,2,z 的格可能非空。 -/
structure Row where
  zero : Addr
  one : Addr
  two : Addr
  parent : Option Addr

def fillRoot : Symbol → Option Row
  | [t] =>
    let (q,h) := ofLex t
    if q = 2 ∧ h = level h.deg then some ⟨ground,secondRow,h,none⟩ else none
  | _ => none

/-- 来自 z 的 L 先投影到三锚，再由第二条严格记录覆盖第 2 格并补齐 B。
    只来自 z 的 B 则将源第 2 格压到 B。 -/
def fillChild (z : ℕ) (src : Row) (c : Symbol) : Option Row :=
  if c = copyRow z then some ⟨ground,secondRow,level 1,some ground⟩ else
  if c = [entry z secondRow] then
    some ⟨src.zero,src.one,min src.two secondRow,some secondRow⟩ else none

/-- 第 2 锚的 L、B 两次损失依次为 2 和 1。以剩余质量累加。 -/
def sums (v lossL lossB : ℕ) :=
  let l := v - lossL
  (l,l + (l - lossB))

def anchor := sums 4 (1+1) 1

def mass2 (h : Addr) : Option ℕ :=
  if h = level h.deg then some (anchor.2 + h.deg + 1) else
  if h = secondRow then some anchor.2 else if h = ground then some anchor.1 else none

/-- 根的前两项损失分别来自三个父的 L 和后两个父的 B。子列从不索取更高的质量。 -/
def profile (v : ℕ) := sums v (1+1+anchor.1) (1+(anchor.2-anchor.1))

def save (p : ℕ × ℕ) (r : Row) : Option ℕ := do
  if r.zero ≠ ground ∨ r.one ≠ secondRow then none else
    let x ← mass2 r.two
    let y ← match r.parent with
      | none => some 0
      | some h => if h = ground then some p.1 else if h = secondRow then some p.2 else none
    return 1+1+2+x+y

def decode (z : ℕ) : List Symbol → Option Y
  | [] => none
  | c::cs => do
    let src ← fillRoot c
    let v ← save (0,0) src
    let tail ← cs.mapM (fun a => (fillChild z src a).bind (save (profile v)))
    return v :: tail

def writeBlock (z : ℕ) (t : YTree) : Option Y := do
  let b ← put t
  decode z (render z b)

/-- 块内没有延迟插入，外部索引从原生第 3 列起递增。 -/
def emit (ts : List YTree) (start : ℕ) : Option Y :=
  ts.foldr (fun t next z => do
    let xs ← writeBlock z t
    let ys ← next (z+xs.length)
    return xs ++ ys) (fun _ => some []) start

def writeY (ts : List YTree) : Option Y := (emit ts 3).map (4 :: ·)

theorem emit_cons (t : YTree) (ts : List YTree) (z : ℕ) :
    emit (t::ts) z = (writeBlock z t).bind (fun xs =>
      (emit ts (z+xs.length)).bind fun ys => some (xs ++ ys)) := rfl

theorem root_value (d : ℕ) : save (0,0) ⟨ground,secondRow,level d,none⟩ = some (d+8) := by
  simp [save,mass2,anchor,sums,level];omega

theorem block_single (d z : ℕ) (t : YTree) (e : put t = some ⟨d,0,0⟩) :
    writeBlock z t = some [d+8] := by
  rw [writeBlock,e,Option.bind_eq_bind,Option.bind_some,render_eq]
  change decode z [[entry 2 (level d)]] = _
  have a : fillRoot [entry 2 (level d)] = some ⟨ground,secondRow,level d,none⟩ := by
    simp [fillRoot,entry,level]
  rw [decode,a,Option.bind_eq_bind,Option.bind_some,root_value];rfl
end R5ZStableLineY
