import R5ZRaiseJointYRead
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZRaiseJointY
open R5Z R5ZZoneYRun R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZYZone R5Z.Cantor
open R5Z.Letter (Word Blocks Sorted Admissible)
variable {w z u v x : Word} {ds es bs xs ys zs : Blocks} {b c : Books}

/-- 合并两列实树，按实际合册计价一次，分开装词并读出。 -/
def joint (w z : Word) : Option (Blocks × Blocks) := do
  let ys ← Named.promote Codec.words (max w.length z.length) (trees w ++ trees z)
  let bs ← raisedLetters (lifted w (ys.take (trees w).length))
  let ds ← raisedLetters (lifted z (ys.drop (trees w).length))
  return (bs,ds)

/-- 单头程序运行结束后，按原册到目标册的两段位置逐字换名。 -/
def remap (c : Books) (w : Word) : Option Blocks := do
  let p ← promote w
  p.2.mapM (rename (relabel p.1 c))

def UsedTag (b c : Books) (y : Word) :=
  ∃ i j, i < b.old.length+b.high.length ∧ reindex b c i = some j ∧ y = Codec.words.tag j

structure Raised (c : Books) (w : Word) (bs : Blocks) : Prop where
  head : RealHead w
  ext : Extension (book w) c
  paired : ∃ ys, List.Forall₂ (Charged c) (trees w) ys ∧ raisedLetters (lifted w ys) = some bs ∧
    raisedRestore bs = lifted w ys
  mapped : remap c w = some bs
  internal : LettersOK bs
  sorted : Sorted bs
  allowed : bs = [] ∨ Admissible bs
  support : ∀ x, x ∈ R5ZRenameY.directory bs ↔ UsedTag (book w) c x
  inverse : demote c bs = some w

theorem exact_support (s : Stage w u v ys xs) (e : Extension (book w) c)
    (p : rename (relabel (book w) c) (4::u) = some (4::z)) :
    x ∈ supportLeaves (4::z) ↔ UsedTag (book w) c x := by
  have j : names (4::u) ⊆ ys := by rw [s.values_eq];exact List.Subset.refl _
  have r := R5ZRenameY.restrict e.increasing (fun _ _ => (available s e).used j)
  rw [(renamed (R5ZRaisedInsideY.internal s) r p).2.2.2.2.1,UsedTag]
  simp only [Used,supportLeaves,s.values_eq,s.directory_eq,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨_,⟨i,h,rfl⟩,k⟩
    rw [relabel,Codec.words_ok.index,Option.bind_some] at k
    obtain ⟨j,t,rfl⟩ := Option.map_eq_some_iff.mp k
    exact ⟨i,j,h,t,rfl⟩
  rintro ⟨i,j,h,t,rfl⟩;exact ⟨_,⟨i,h,rfl⟩,TaggedMap.exec ⟨i,j,rfl,rfl,t⟩⟩

theorem mount (a : RealHead w) (e : Extension (book w) c) (q : List.Forall₂ (Charged c) (trees w) zs) :
    ∃ bs, raisedLetters (lifted w zs) = some bs ∧ Raised c w bs := by
  obtain ⟨ys,u,v,xs,s⟩ := stage a
  obtain ⟨ds,f,t,_⟩ := R5ZRaisedInsideY.result s
  obtain ⟨_,z,_,k,_⟩ := price_trace a q
  have m := lift_rename s e q;rw [k] at m
  obtain ⟨h,g,y⟩ := reread s e q k
  obtain ⟨bs,i,d,j,r,b⟩ := R5ZRaiseImageY.raw_read h
  have l (x) : x ∈ R5ZRenameY.directory bs ↔ UsedTag (book w) c x := by
    rw [←b];exact exact_support s e m
  have al := R5ZRaiseImageY.admitted i d (fun _ u => by obtain ⟨_,_,_,_,e⟩ := (l _).mp u;exact ⟨_,e⟩)
  have out : raisedLetters (lifted w zs) = some bs := k.symm ▸ j
  refine ⟨_,out,a,e,⟨_,q,out,r.trans k.symm⟩,?_,i,d,al,l,back a.1 q g y al r⟩
  simp only [remap,t,Option.bind_eq_bind,Option.bind_some]
  exact (read_rename e.increasing (available s e) s f (z:=z) m).symm.trans j

theorem Raised.trace (a : Raised c w bs) : ∃ x z, w = 4::x ∧ raisedRestore bs = base z ∧ Trace c anchor x z := by
  obtain ⟨_,q,_,r⟩ := a.paired
  obtain ⟨_,_,y,b,t⟩ := price_trace a.head q
  exact ⟨_,_,y,r.trans b,t⟩

theorem Raised.compare (a : Raised c w bs) (b : Raised c z ds) : w < z ↔ bs < ds := by
  obtain ⟨_,_,r,k,h⟩ := a.trace;obtain ⟨_,_,s,y,l⟩ := b.trace
  rw [R5ZRaiseImageY.raw_order a.internal a.sorted b.internal b.sorted,r,s,k,y,base,base,Thin.lex_left]
  simpa using h.order a.ext.dst l

theorem Raised.map (a : Raised c w bs) (p : promote w = some (book w,ds)) :
    ds.mapM (rename (relabel (book w) c)) = some bs := by
  simpa only [remap,p,Option.bind_eq_bind,Option.bind_some] using a.mapped

theorem Raised.directory (a : Raised c w bs) : x ∈ R5ZRenameY.directory bs ↔
    (∃ y ∈ (book w).old, x = Codec.words.tag (c.old.idxOf y)) ∨
    (∃ y ∈ (book w).high, x = Codec.words.tag (c.old.length+c.high.idxOf y)) := by
  have e := a.ext
  rw [a.support]
  constructor
  · rintro ⟨i,j,_,p,rfl⟩
    rcases cases_index e p with ⟨y,h,k⟩|⟨y,l,t,rfl,rfl,h,k⟩
    · exact .inl ⟨y,List.mem_of_getElem? h,congrArg Codec.words.tag (Option.some.inj
        (((Table.lookup e.dst.old.order).mpr k).symm.trans ((Table.lookup e.dst.old.order).mpr
          (List.getElem?_idxOf (List.mem_of_getElem? k)))))⟩
    exact .inr ⟨y,List.mem_of_getElem? h,congrArg (fun n => Codec.words.tag (c.old.length+n)) (Option.some.inj
      (((Table.lookup e.dst.high).mpr k).symm.trans ((Table.lookup e.dst.high).mpr
        (List.getElem?_idxOf (List.mem_of_getElem? k)))))⟩
  rintro (⟨y,h,rfl⟩|⟨y,h,rfl⟩)
  · exact ⟨_,_,(List.idxOf_lt_length_iff.mpr h).trans_le (Nat.le_add_right _ _),e.low
      ((Table.lookup e.src.old.order).mpr (List.getElem?_idxOf h))
      ((Table.lookup e.dst.old.order).mpr (List.getElem?_idxOf (e.old h))),rfl⟩
  exact ⟨_,_,Nat.add_lt_add_left (List.idxOf_lt_length_iff.mpr h) _,e.top
    ((Table.lookup e.src.high).mpr (List.getElem?_idxOf h))
    ((Table.lookup e.dst.high).mpr (List.getElem?_idxOf (e.high h))),rfl⟩

/-- 两枚实头共同计价、读词、逐字换名和严格比较。 -/
theorem joint_run (a : RealHead w) (b : RealHead z) :
    ∃ bs ds, joint w z = some (bs,ds) ∧ Raised (common w z) w bs ∧ Raised (common w z) z ds ∧
      (w < z ↔ bs < ds) := by
  obtain ⟨u,v⟩ := extensions a.1 b.1
  obtain ⟨_,p,r⟩ := batch (inputs a.1 b.1)
  obtain ⟨_,_,rfl,k,l⟩ := split r
  obtain ⟨bs,y,h⟩ := mount a u k
  obtain ⟨ds,t,j⟩ := mount b v l
  refine ⟨bs,ds,?_,h,j,h.compare j⟩
  simp only [joint,p,Option.bind_eq_bind,Option.bind_some,k.length_eq,List.take_left,List.drop_left,y,t];rfl

theorem joint_eq (a : RealHead w) (b : RealHead z) :
    joint w z = (do
      let bs ← remap (common w z) w
      let ds ← remap (common w z) z
      return (bs,ds)) := by
  obtain ⟨_,_,p,g,h,_⟩ := joint_run a b
  rw [p,g.mapped,h.mapped];rfl

theorem order (a : RealHead w) (b : RealHead z) (p : promote w = some (book w,xs))
    (q : promote z = some (book z,ys)) : ∃ bs ds, joint w z = some (bs,ds) ∧
    xs.mapM (rename (relabel (book w) (common w z))) = some bs ∧
    ys.mapM (rename (relabel (book z) (common w z))) = some ds ∧
    (w < z ↔ bs < ds) ∧ (w = z ↔ bs = ds) := by
  obtain ⟨bs,ds,m,g,h,o⟩ := joint_run a b
  refine ⟨_,_,m,g.map p,h.map q,o,?_⟩
  exact ⟨fun y => Option.some.inj (by rw [←g.mapped,←h.mapped];exact congrArg (remap _) y),
    fun y => Option.some.inj (by rw [←g.inverse,←h.inverse];exact congrArg (demote _) y)⟩
end R5ZRaiseJointY
