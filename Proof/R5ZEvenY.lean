import R5ZEvenYSwap
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace R5ZEvenY
open R5Z R5ZStableScanY R5ZHeadWF R5ZStableY R5ZTipStruct
open R5ZRenameBT (least)
open BTBMS (Forest)

/-- 单字母原词的读入口。 -/
def readOriginal (y : Y) : Option (List YTree) := do
  let [w] := LetterRun.entry y | none
  read w

/-- 分块写器覆盖上游扫描器的全部稳定成功域，再经原生标准性和字母检查。 -/
def lineOriginal (ts : List YTree) :=
  (R5ZStableLineY.writeY ts).bind (fun w => YRestore.read? [w])

theorem all_read {w : Y} {ts : List YTree} (f : yFace.Fin w) (h : stable w = true)
    (u : read w = some ts) (r : Y → Option Forest) (q : Forest → Option Y) (d : Forest) :
    let y := YRestore.restoreY [w]
    LetterRun.entry y = [w] ∧ YRestore.read? [w] = some y ∧ readOriginal y = some ts ∧
    lineOriginal ts = some y ∧ (lineOriginal ts).bind readOriginal = some ts ∧
    ∃ bs, resolveTrees yCodec bCodec (go r) w 5 ts = some (ts.flatMap R5ZStableLineY.hits,bs) ∧
      resolveTrees bCodec yCodec (back q) d 5 bs =
        some ((ts.flatMap R5ZStableLineY.hits).map Prod.swap,ts) ∧
      (resolveTrees bCodec yCodec (back q) d 5 bs).bind (fun p => lineOriginal p.2) = some y := by
  intro y
  obtain ⟨s,e,k,a,b,_⟩ := R5ZStableEntryY.entry f h
  have c : LetterRun.entry y = [w] := by unfold y;rw [b,a]
  have v : YRestore.read? [w] = some y := YRestore.read_iff.mpr ⟨s,b.symm,e,k⟩
  have g : readOriginal y = some ts := by rw [readOriginal,c];exact u
  have l : lineOriginal ts = some y := by
    rw [lineOriginal,R5ZStableLineY.inverse f h u,Option.bind_some,v]
  obtain ⟨bs,p,z,_⟩ := R5ZStableLineY.round_all r q (fresh (bCodec.headLeaves d)) f h u
  exact ⟨c,v,g,l,by rw [l,Option.bind_some,g],bs,p,z,by rw [resolveTrees,z];exact l⟩

theorem roundtrip (p : Bool) :
    read (head p) = some [source p] ∧ writeY [source p] = some (head p) ∧
    R5ZStableLineY.checkedWrite [source p] = some (head p) ∧
    (read (head p)).bind writeY = some (head p) ∧
    (writeY [source p]).bind read = some [source p] ∧
    readOriginal (original p) = some [source p] ∧ writeOriginal [source p] = some (original p) ∧
    (readOriginal (original p)).bind writeOriginal = some (original p) ∧
    (writeOriginal [source p]).bind readOriginal = some [source p] := by
  obtain ⟨f,h,u⟩ := permission p
  obtain ⟨_,_,_,_,_,k,_,_,_,_,a⟩ := external p
  have v : readOriginal (original p) = some [source p] := by rw [readOriginal,k];exact u
  have w : writeOriginal [source p] = some (original p) := by
    rw [writeOriginal,written,Option.bind_some,a]
  refine ⟨u,written p,(R5ZStableLineY.checked_domain f h).mpr u,?_,?_,v,w,?_,?_⟩
  all_goals simp only [u,written,v,w,Option.bind_some]

theorem tree_support (p : Bool) :
    (R5ZTipStruct.scan yCodec.leaves 5).tree (source p) = yCodec.headLeaves (head p) ∧
    yCodec.headLeaves (head p) = [] ∧
    (R5ZTipStruct.scan bCodec.leaves 5).tree (target p.toNat) = [] := by
  cases p <;> exact ⟨rfl,rfl,rfl⟩

/-- 逆向的普通实头参数 d 可任取，换树程序仍按 d 的实际支撑起算。 -/
def fromB (q : Forest → Option Y) (d : Forest) (ts : List (Tree Forest)) :=
  (resolveTrees bCodec yCodec (back q) d 4 ts).bind (fun a => writeY a.2)

theorem callback (p : Bool) (r : Y → Option Forest) (q : Forest → Option Y) (d : Forest) :
    (read (head p)).bind (resolveTrees yCodec bCodec (go r) (head p) 4) =
      some (List.replicate p.toNat ([4],least),[target p.toNat]) ∧
    resolveTrees bCodec yCodec (back q) d 4 [target p.toNat] =
      some (List.replicate p.toNat (least,[4]),[source p]) ∧
    fromB q d [target p.toNat] = some (head p) ∧
    (resolveTrees bCodec yCodec (back q) d 4 [target p.toNat]).bind
      (fun a => writeOriginal a.2) = some (original p) := by
  obtain ⟨a,b⟩ := resolved r q (head p) d p.toNat
  rw [←shape] at a b
  obtain ⟨u,v,_,_,_,_,w,_⟩ := roundtrip p
  exact ⟨by rw [u];exact a,b,by rw [fromB,b];exact v,by rw [b];exact w⟩

theorem branch_inverse (q : Forest → Option Y) (d : Forest) :
    fromB q d [ordinary] = some sample ∧ writeY [branch] = some sample ∧
    writeOriginal [branch] = some [1,2,4,8,13] :=
  ⟨(callback true (fun _ => none) q d).2.2.1,written true,(roundtrip true).2.2.2.2.2.2.1⟩

theorem common_inverse (q : Forest → Option Y) (d : Forest) :
    fromB q d [R5ZStableLineY.other 0] = some [4,8] ∧
    writeY [R5ZStableLineY.tree 0 0] = some [4,8] ∧
    writeOriginal [R5ZStableLineY.tree 0 0] = some [1,2,4,8] :=
  ⟨(callback false (fun _ => none) q d).2.2.1,written false,(roundtrip false).2.2.2.2.2.2.1⟩
end R5ZEvenY
