import R5ZStableLineYFee
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZStableLineY
open R5Z R5Z.Outer R5Z.OY R5Z.Fee R5Z.Failure R5ZStableScanY
open R5ZStableEntryY (level level_mono copyRow)
open OmegaY.Normalization Scale Table

/-- 不含延迟信号的根块，副列与偶孩子都只向块首 z 和前三锚索取格。 -/
structure Block where
  height : ℕ
  copies : ℕ
  high : ℕ
  deriving DecidableEq

def contract (n : ℕ) : Option (List YPacket) :=
  match n with
  | 0 => none
  | k+1 => some (List.replicate k empty)

/-- 这里只消费确实为空的私料。 -/
def privateRows (n : ℕ) := (contract n).map List.length

def saturated (pay : List Key) (high : ℕ) : Option Block := do
  if pay = [unit] then return ⟨0,0,high⟩
  let a ← pay.head?
  let (d,v) := ofLex a
  if (ofLex v).1 ≠ 0 then none else
    let rows ← privateRows (ofLex v).2
    return ⟨d+1,rows,high⟩

def evenChild : YTree → Bool
  | .mk (.even k body []) (.mk [] []) =>
    decide (k.val = 2 ∧ body = R5ZTipCompress.YSide.encode [1,2,4])
  | _ => false

/-- 仅根的 1 号头。轴 2 初始无 holder。 -/
def put : YTree → Option Block
  | .mk (.odd 0 r hs) (.mk [] []) => do
    if hs.all evenChild then saturated (← allocate r) hs.length else none
  | _ => none

def tree (d n : ℕ) (hs : List YTree := []) : YTree :=
  .mk (.odd 0 [(0,up (d,n))] hs) empty

theorem charge (d n : ℕ) (hs : List YTree) (h : hs.all evenChild) :
    put (tree d (n+1) hs) = some ⟨d+1,n,hs.length⟩ := by
  have k := (unit_pos d n).ne.symm
  simp [put,tree,empty,h,fee,saturated,k]
  simp [leaf,privateRows,contract]

theorem basal (hs : List YTree) (h : hs.all evenChild) :
    put (tree 0 0 hs) = some ⟨0,0,hs.length⟩ := by
  simp only [tree,empty,put,h,if_true,show up (0,0) = .mk [] [] from rfl]
  rfl

/-- 从晚父到早父列出非空格。grant 将 2 以前的非空格一律置 L。 -/
def grant (d : ℕ) : Symbol := [entry 2 (level d),entry 1 ground,entry 0 ground]
def privateRow (z : ℕ) := entry z ground :: grant 1
def evenRow (z : ℕ) : Symbol :=
  [entry z secondRow, entry 2 secondRow, entry 1 secondRow, entry 0 ground]

def keep (stack : Symbol) (t : Item) :=
  match stack with
  | [] => [t]
  | a::_ => if (ofLex a).2 < (ofLex t).2 then t::stack else stack

def strict (xs : Symbol) := (xs.foldl keep []).reverse

theorem grant_record (d : ℕ) : strict (grant d) = [entry 2 (level d)] := by
  have e : ¬level d < ground := ((first_lt.trans public_lt).trans_le
    (level_mono.monotone (Nat.zero_le d))).not_gt
  simp [strict,grant,keep,entry,e]

theorem private_record (z : ℕ) : strict (privateRow z) = copyRow z := by
  have e : ground < level 1 := (first_lt.trans public_lt).trans (level_mono (by decide : 0 < 1))
  simp [strict,privateRow,grant,keep,entry,e,e.not_gt,copyRow]

theorem even_record (z : ℕ) : strict (evenRow z) = [entry z secondRow] := by
  simp [strict,evenRow,keep,entry,first_lt.not_gt]

def render (z : ℕ) (b : Block) :=
  (grant b.height :: (List.replicate b.copies (privateRow z) ++
   List.replicate b.high (evenRow z))).map strict

theorem render_eq (z : ℕ) (b : Block) : render z b = [entry 2 (level b.height)] ::
    (List.replicate b.copies (copyRow z) ++ List.replicate b.high [entry z secondRow]) := by
  simp only [render,List.map_cons,grant_record,List.map_append,List.map_replicate,private_record,even_record]
end R5ZStableLineY
