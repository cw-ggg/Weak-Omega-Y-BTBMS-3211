import R5ZFullWriteYEmit
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 16000
namespace R5ZFullWriteY
open R5Z R5Z.Fee R5Z.Outer R5Z.Failure R5ZStableScanY R5Z.LetterRun
open OmegaY.Normalization.Scale Table Machine

/-- 低于等于 h 的可用地址枚举，在源列的最高格处截断。 -/
def project (g : Grid) (j : ℕ) (h : Addr) (i : ℕ) : Option Addr := do
  let a ← (← g[j]?)[i]?.join
  if a ≤ h then return a
  let c := (restore g).cols i
  ((through c i h).map Prod.fst).max?

def insertRecord (g : Grid) (c : Line) (t : Item) : Line :=
  let (j,h) := ofLex t
  c.mapIdx fun i b =>
    if i < j then max b (project g j h i) else if i = j then some h else b

/-- 单记录为本名时，所有旧格均低于该记录。 -/
def fillRow (g : Grid) (s : Symbol) : Option Line := do
  match s with
  | [t] =>
    let (q,h) := ofLex t
    if h = bare q h.deg then
      let c ← g[q]?
      return c ++ some h :: List.replicate (g.length-q-1) none
  | _ => pure ()
  return s.foldl (insertRecord g) (List.replicate g.length none)

def anchors : Grid := [[],[some ground],[some ground,some secondRow]]

def fill (rs : List Symbol) := rs.foldlM (fun g s => do return g ++ [← fillRow g s]) anchors

def writeY (ts : List YTree) : Option Y := do
  let rs ← render ts
  let g ← fill rs
  return (decode g).drop 2
end R5ZFullWriteY
