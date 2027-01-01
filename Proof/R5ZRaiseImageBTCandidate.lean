import R5ZRaiseImageBTRestore
set_option maxHeartbeats 2100000
namespace R5ZRaiseImageBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZRaisedBT R5ZRaiseDescBT
open R5ZTreeBT (book depth raiseHead)
open R5Z.Cantor hiding pair
open R5Z.Cantor.Codec (forests forests_ok forest_ready)
open R5ZRenameBT (On Graph Result)
variable {d e y z : Forest} {S : List Forest} {w : List Forest} {b : Book}

/-- 许可上层词及其实际使用的名册。 -/
structure Input (b : Book) (w : List Forest) : Prop where
  legal : Legal b
  valid : Valid w
  full : atoms (dropBase (joinLetters w)) = labels (b.old.length+b.high.length)

/-- 反装候选头。没有假定供应。 -/
structure Candidate (b : Book) (w : List Forest) (d : Forest) : Prop where
  block : DoubleBlock d
  bare_free : bare 1 ∉ d.cols.tail
  pair_free : pair 1 ∉ d.cols.tail
  safe : SafeHead d
  solid : ∀ l ∈ (lifted d).2, Solid l
  actual : book d = b
  skeleton : (lifted d).1 = (extractZones false (joinLetters w)).1
  paired : Paired (Charged b) (lifted d).2 (vals (joinLetters w))
  aligned : AtRoot (Charged b) d (joinLetters w)
  lower : demoteWord (depth d) b w = some d
  upper : raiseHead d = some (joinLetters w)
  word_eq : word d = some w

theorem inverse (h : Input b w) : ∃ d, Candidate b w d := by
  obtain ⟨n,g,k⟩ := upper_values h.valid
  have a := k.trans h.full
  obtain ⟨ls,r,s⟩ := invert_values h.legal n g (by rw [a];exact List.Subset.refl _)
  have dir := directory_eq h.legal a r s
  have de := demote_values s r
  obtain ⟨_,xs,p,t⟩ := (batch_of_solid s).run
  rw [dir] at t
  obtain rfl := paired_unique h.legal t r
  obtain ⟨q,u,f⟩ := h.valid.decode
  obtain ⟨x,j⟩ := R5ZPaste.check_iff.mp q
  rw [j] at u r de p f
  obtain ⟨cs,sa,l,pa⟩ := fill_table (x:=x) u s r.length_eq
  let d : Forest := .node (doubleRoot::cs)
  have ls_eq : (lifted d).2 = ls := congrArg Prod.snd l
  have dep : depth d = cost ls := by rw [R5ZTreeBT.depth,ls_eq]
  have pr : R5ZTreeBT.promote d = some (vals x.val.val) := by
    rw [R5ZTreeBT.promote,R5ZTreeBT.packets,ls_eq,dep];exact p
  have up : raiseHead d = some x.val.val := by rw [raiseHead,pr,Option.bind_some];exact pa
  have pairs : Paired (Charged b) (lifted d).2 (vals x.val.val) := by rw [ls_eq];exact r
  obtain ⟨y,z,_,al⟩ := safe_pack sa pairs
  obtain rfl := Option.some.inj (z.symm.trans pa)
  obtain ⟨db,ba,pe⟩ := rev_shape u al
  refine ⟨d,db,ba,pe,sa,by rw [ls_eq];exact s,?_,by rw [j];have ll := congrArg Prod.fst l;exact ll,by rw [j];exact pairs,by rw [j];exact al,?_,
    by rw [j];exact up,by rw [word,up,Option.map_some,f]⟩
  · rw [book,R5ZTreeBT.packets,ls_eq,dep];exact dir
  rw [demoteWord,R5ZTreeBT.lowerHead,dep,j]
  change (R5ZTreeBT.demote (cost ls) b (vals x.val.val)).bind (restore _) = _
  rw [de,Option.bind_some,restore,← l];exact head_back sa
end R5ZRaiseImageBT
