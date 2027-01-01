import R5ZEvenY
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 16000
namespace R5ZEvenY
open R5Z R5Z.Fee R5Z.Outer R5ZStableScanY R5ZHeadWF R5ZStableY
open R5ZZoneYRun (fullHead supportLeaves)
open R5ZSelfWriteY (Valid Returns from_rows cells)
open OmegaY.Normalization.Scale Table Machine
open OmegaY.Expansion.Dynamics (Expr)
open R5Z.LetterRun (Grid Line)
open R5Z.StrongRun (rows)
open R5ZFullWriteY (fill digits_eq)
open R5ZStableEntryY (ystop outerStop)
open R5ZTipCompress

/-- 路径 [2,3]，首偶列 4，后续实列仍在父 3 付 B。
    若最后一个非空的实父是 4 且只给 L，就须切到低包，本分支拒绝。 -/
def startCells : Line := [some ground,some secondRow,some secondRow,some secondRow]

def realRow (c : Line) : Bool := c.take 4 == startCells &&
  ((c.drop 5).any Option.isSome || (c[4]?.join).any (fun h => decide (ground < h)))

def childOf (y : Y) : YTree := .mk (.even two (YSide.encode (y.map Int.ofNat)) []) empty

def readEven (w : Y) : Option (List YTree) := do
  let y := fullHead w
  guard (w.head? == some 4 && y[3]? == some 8 && y[4]? != some 9)
  guard (outerStop y 3 == 4 && ystop y 3 == y.length && ystop y 4 == y.length)
  let pay ← amount y 3
  let g := rows (CrownThin.input y)
  guard (g[4]? == some startCells && (g.drop 5).all realRow)
  let body := readSpine 4 ((g.drop 5).map (List.drop 4))
  return [charged 0 (charges [pay]) (.mk [childOf body] [])]

def extended (p : Bool) : Y := if p then [4,8,13,20,28] else [4,8,13,20]
def nested (p : Bool) := host [] [childOf (original p)]
def extendedTable (p : Bool) : Grid := table true ++ [startCells ++ [some (bare 4 0)]] ++
  if p then [startCells ++ [some secondRow,some secondRow]] else []

def extendedRecords (p : Bool) : List Symbol := recordsAt 3 1 ++ [[entry 4 (bare 4 0)]] ++
  if p then [[entry 5 secondRow]] else []

theorem extended_ok (p : Bool) : Valid (extendedTable p) ∧ Returns (extendedTable p) 2 ∧
    Returns (extendedTable p) 1 := by unfold Valid Returns; cases p <;> decide +kernel

theorem extended_digits (p : Bool) : LetterRun.decode (extendedTable p) = fullHead (extended p) := by
  rw [digits_eq]; cases p <;> decide +kernel

theorem original_grid (p : Bool) : rows (CrownThin.input (original p)) = table p := by
  obtain ⟨s,e,a,_⟩ := from_rows (table_ok p).1 (table_ok p).2.1
  rw [←decoded,←e];exact a

theorem extended_grid (p : Bool) : rows (CrownThin.input (fullHead (extended p))) = extendedTable p := by
  obtain ⟨s,e,a,_⟩ := from_rows (extended_ok p).1 (extended_ok p).2.1
  rw [←extended_digits,←e];exact a

theorem spine_back (p : Bool) :
    readSpine 4 (((extendedTable p).drop 5).map (List.drop 4)) = original p := by
  have k : ((extendedTable p).drop 5).map (List.drop 4) = (spine (original p)).map (move 4) := by
    rw [spine,original_grid];cases p <;> decide +kernel
  have u : ∀ c ∈ spine (original p), c.take 2 = [some ground,some secondRow] := by
    rw [spine,original_grid];cases p <;> decide +kernel
  obtain ⟨s,h,_⟩ := native_trace p
  rw [k,←h]
  rw [←h] at u
  exact recover_spine (by rw [h];cases p <;> rfl) (by decide) u

theorem extended_read (p : Bool) : readEven (extended p) = some [nested p] := by
  unfold readEven
  simp only [extended_grid,spine_back]
  cases p <;> rfl

theorem extended_render (p : Bool) : render 3 [nested p] = some (extendedRecords p) := by
  have a : payload (YSide.encode ((original p).map Int.ofNat)) = some (original p) := by cases p <;> rfl
  have h : highRows 3 4 [childOf (original p)] = some (R5ZStableLineY.evenRow 3 ::
      ((table p).drop 3).map (reindexed 3 4)) := by
    rw [childOf,empty,highRows,List.foldr_cons,highStep]
    simp only [show (two.val == 2) = true from rfl,guard,Option.pure_def,Option.bind_eq_bind,
      Option.bind_some,a,spine,original_grid,List.foldr_nil,List.append_nil,if_true]
  have e : block 3 (nested p) = some (extendedRecords p) := by
    change (highRows 3 4 [childOf (original p)]).bind (fun r =>
        some (([[entry 2 publicRow]] ++ r).map R5ZStableLineY.strict)) = _
    rw [h];cases p <;> decide +kernel
  exact render_one 3 _ e

theorem extended_fill (p : Bool) : fill (extendedRecords p) = some (extendedTable p) := by
  cases p <;> decide +kernel

theorem extended_write (p : Bool) : writeY [nested p] = some (extended p) := by
  rw [writeY,extended_render,Option.bind_some,extended_fill,Option.map_some,extended_digits];rfl

theorem nested_call (p : Bool) (m : ℕ) (r : Y → Option BTBMS.Forest) :
    yCodec.compressTip m two (YSide.encode ((original p).map Int.ofNat)) [] = some (head p,[]) ∧
    yCodec.expandTip m two (head p) [] = some (YSide.encode ((original p).map Int.ofNat),[]) ∧
    (go r).head (head p) = (r (head p)).filter R5ZStableBT.stable ∧
    head p < extended p ∧ (head p).length < (extended p).length := by
  refine ⟨?_,?_,(domain p r).2.2.2.2.2.2.2.2,?_,?_⟩
  all_goals cases p <;> first | rfl | decide +kernel

theorem extended_native (p : Bool) :
    yFace.Fin (extended p) ∧ stable (extended p) = true ∧ supportLeaves (extended p) = [] ∧
    ∃ s : Expr, s.val = fullHead (extended p) ∧ Failure.Local (code s) 2 ∧ Letter.Relative s ∧
      render 3 [nested p] = some (after (code s) 2) ∧
      (render 3 [nested p]).bind fill = some (rows (quickInput s)) := by
  obtain ⟨g,a,b⟩ := extended_ok p
  obtain ⟨s,e,r,l,z⟩ := from_rows g a
  obtain ⟨t,v,_,k,_⟩ := from_rows g b
  have eq : t = s := Subtype.ext (v.trans e.symm)
  subst t
  have u := e.trans (extended_digits p)
  have d : Letter.Double (extended p) := by
    cases p
    · exact ⟨[8,13,20],rfl,by decide⟩
    exact ⟨[8,13,20,28],rfl,by decide⟩
  have m : supportLeaves (extended p) = [] := by cases p <;> rfl
  refine ⟨⟨⟨⟨d,s,u,l⟩,?_⟩,?_⟩,by cases p <;> decide +kernel,m,s,u,l,k,?_,?_⟩
  · cases p
    · exact ⟨[8,13,20],rfl,by intro i q;simp at q;omega⟩
    exact ⟨[8,13,20,28],rfl,by intro i q;simp at q;omega⟩
  · intro x h;change x ∈ supportLeaves (extended p) at h;rw [m] at h;contradiction
  · rw [extended_render,z];cases p <;> decide +kernel
  rw [extended_render,Option.bind_some,extended_fill,r]

theorem extended_roundtrip (p : Bool) :
    (readEven (extended p)).bind writeY = some (extended p) ∧
    (writeY [nested p]).bind readEven = some [nested p] ∧
    LetterRun.entry (fullHead (extended p)) = [extended p] ∧
    CrownThin.crown (fullHead (extended p)) = fullHead (extended p) ∧
    YRestore.read? [extended p] = some (fullHead (extended p)) ∧
    (readEven (extended p)).bind writeOriginal = some (fullHead (extended p)) := by
  obtain ⟨f,_,_,s,e,_,l,_⟩ := extended_native p
  obtain ⟨_,_,_,_,u,_,_,c,_,r⟩ := direct e f.1.1.1 l
  rw [e] at u c r
  rw [extended_read,Option.bind_some,extended_write,Option.bind_some,extended_read,
    Option.bind_some,writeOriginal,extended_write,Option.bind_some,r]
  exact ⟨rfl,rfl,u,c,rfl,rfl⟩

/-- 从长骨架压出的实头，正是经普通森林换回、写表得到的那个头。 -/
theorem inner_inverse (p : Bool) (m : ℕ) (q : BTBMS.Forest → Option Y) (d : BTBMS.Forest) :
    (yCodec.compressTip m two (YSide.encode ((original p).map Int.ofNat)) []).map Prod.fst =
      fromB q d [target p.toNat] ∧
    (fromB q d [target p.toNat]).bind (fun w => yCodec.expandTip m two w []) =
      some (YSide.encode ((original p).map Int.ofNat),[]) := by
  obtain ⟨a,b,_⟩ := nested_call p m (fun _ => none)
  rw [(callback p (fun _ => none) q d).2.2.1,a,Option.map_some,Option.bind_some]
  exact ⟨rfl,b⟩
end R5ZEvenY
