import R5ZEvenYBody
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace R5ZEvenY
open R5Z R5Z.Outer R5Z.Fee R5ZStableScanY R5ZFullWriteY
open R5ZStableLineY (evenChild evenRow strict unit)
open OmegaY.Normalization.Scale Table

/-- 只走名次 0 且在低行付清的根。高孩子逐棵检查号、带符号骨架、弱区与低包。 -/
def block (z : ℕ) : YTree → Option (List Symbol)
  | .mk (.odd 0 cs hs) (.mk [] []) => do
    let charges ← cs.mapM readCost
    let path : Path := [(2,{})]
    guard (reuse 2 0 path charges).isNone
    let a ← allocate 2 path charges
    guard (a.rest.isEmpty && a.bridge.isNone)
    let node ← saturated z 2 1 a hs
    let ys ← highRows z (z + node.columns.length) hs
    return (node.columns ++ ys).map strict
  | _ => none

/-- 绝对列号从补锚后的 3 起算，随各根写出的列数前进。 -/
def render (z : ℕ) (ts : List YTree) : Option (List Symbol) :=
  ts.foldr (fun t next i => do
    let rs ← block i t
    return rs ++ (← next (i + rs.length))) (fun _ => some []) z

theorem render_one (z : ℕ) (t : YTree) {rs : List Symbol} (h : block z t = some rs) :
    render z [t] = some rs := by
  simp [render,h]

def writeY (ts : List YTree) : Option Y :=
  ((render 3 ts).bind fill).map (fun g => (LetterRun.decode g).drop 2)

def writeOriginal (ts : List YTree) : Option Y :=
  (writeY ts).bind (fun w => YRestore.read? [w])

/-- 路径 [2] 上给原两裸再加一裸。没有换父、持有者、私片和补发。 -/
def settled : Allocation :=
  {axis := ⟨({} : Axis).rows ++ [(publicRow,[unit])],[]⟩,
    total := [unit,unit,unit],last := publicRow,grants := [entry 2 publicRow]}

theorem paid : [(0,empty)].mapM readCost = some [toLex (0,unit)] ∧
    reuse 2 0 [(2,{})] [toLex (0,unit)] = none ∧
    allocate 2 [(2,{})] [toLex (0,unit)] = some settled := ⟨rfl,rfl,rfl⟩

theorem issued (z : ℕ) (hs : List YTree) : saturated z 2 1 settled hs =
    some ⟨settled.axis,[[entry 2 publicRow]]⟩ := rfl

def root (n : ℕ) := R5ZStableLineY.tree 0 0 (List.replicate n evenTree)
def recordsAt (z n : ℕ) : List Symbol := [entry 2 publicRow] :: List.replicate n [entry z secondRow]

theorem short_rows (z i : ℕ) (hs : List YTree) (ok : hs.all evenChild) :
    highRows z i hs = some (List.replicate hs.length (evenRow z)) := by
  induction hs generalizing i with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨k,h⟩ := Bool.and_eq_true_iff.mp ok
    rw [R5ZStableLineY.even_eq k,List.length_cons,List.replicate_succ]
    change (highRows z (i+1) ts).bind (fun ys => some ([evenRow z] ++ ys)) = _
    rw [ih _ h];rfl

theorem basal (z : ℕ) (hs : List YTree) (ok : hs.all evenChild) :
    block z (.mk (.odd 0 [(0,empty)] hs) empty) = some (recordsAt z hs.length) := by
  change block z (.mk (.odd 0 [(0,empty)] hs) (.mk [] [])) = _
  simp only [block,guard,Option.pure_def,Option.bind_eq_bind,Option.bind_some,paid.1,
    paid.2.1,Option.isNone_none,paid.2.2,show (settled.rest.isEmpty && settled.bridge.isNone) = true from rfl,
    issued,short_rows z _ hs ok,List.singleton_append,List.map_cons,List.map_replicate,R5ZStableLineY.even_record];rfl

theorem children (n : ℕ) : (List.replicate n evenTree).all evenChild := by
  exact List.all_eq_true.mpr fun _ m => (List.mem_replicate.mp m).2.symm ▸ (by rfl : evenChild evenTree)

theorem block_root (z n : ℕ) : block z (root n) = some (recordsAt z n) := by
  have e := basal z _ (children n)
  rw [List.length_replicate] at e
  exact e

theorem rendered (z n : ℕ) : render z [root n] = some (recordsAt z n) := by
  exact render_one z _ (block_root z n)

/-- 同一组严格记录也由已有的分块写器生成。 -/
theorem agreement (z n : ℕ) : block z (root n) =
    (R5ZStableLineY.put (root n)).map (R5ZStableLineY.render z) := by
  rw [block_root,root,R5ZStableLineY.basal _ (children n),Option.map_some,
    R5ZStableLineY.render_eq,List.length_replicate];rfl

open R5ZStableLineY (writeBlock fillRoot fillChild profile)

theorem repeated (z n : ℕ) : writeBlock z (root n) = some (8 :: List.replicate n 13) := by
  have e : [entry z secondRow] ≠ R5ZStableEntryY.copyRow z := by simp [R5ZStableEntryY.copyRow]
  have k : (List.replicate n [entry z secondRow]).mapM (fun c =>
      (fillChild z ⟨ground,secondRow,publicRow,none⟩ c).bind (R5ZStableLineY.save (profile 8))) =
      some (List.replicate n 13) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.mapM_cons,fillChild,if_neg e,if_pos rfl,Option.bind_some,
        show R5ZStableLineY.save (profile 8) ⟨ground,secondRow,min publicRow secondRow,some secondRow⟩ = some 13 from rfl,
        Option.bind_eq_bind,Option.bind_some,ih,List.replicate_succ];rfl
  rw [writeBlock,root,R5ZStableLineY.basal _ (children n),Option.bind_eq_bind,Option.bind_some,
    R5ZStableLineY.render_eq,List.length_replicate]
  change R5ZStableLineY.decode z (recordsAt z n) = _
  rw [recordsAt,R5ZStableLineY.decode,
    show fillRoot [entry 2 publicRow] = some ⟨ground,secondRow,publicRow,none⟩ from rfl,
    Option.bind_eq_bind,Option.bind_some,show R5ZStableLineY.save (0,0) ⟨ground,secondRow,publicRow,none⟩ = some 8 from rfl,
    Option.bind_eq_bind,Option.bind_some,k];rfl

theorem many (ns : List ℕ) : R5ZStableLineY.writeY (ns.map root) =
    some (4 :: ns.flatMap (fun n => 8 :: List.replicate n 13)) := by
  have e (z : ℕ) : R5ZStableLineY.emit (ns.map root) z =
      some (ns.flatMap (fun n => 8 :: List.replicate n 13)) := by
    induction ns generalizing z with
    | nil => rfl
    | cons n ns ih =>
      rw [List.map_cons,R5ZStableLineY.emit_cons,repeated,Option.bind_some,ih,List.flatMap_cons];rfl
  rw [R5ZStableLineY.writeY,e];rfl
end R5ZEvenY
