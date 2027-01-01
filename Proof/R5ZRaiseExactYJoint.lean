import R5ZRaiseExactYMount
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZRaiseExactY
open R5Z R5Z.Cantor R5Z.Cantor.Codec R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZZoneYRun R5ZYZone
open R5Z.Letter (Word Blocks Sorted Admissible)
open R5ZRaiseHighY (Tables Full Candidate)
open R5ZRaiseJointY
variable {b c : Books} {f w : Word} {bs ds xs ys : Blocks}

/-- 左列是实头升层后的逐字重标，右列直接重标输入。没有待构造的反装头。 -/
def JointPrice (f : Word) (b : Books) (bs xs ys : Blocks) : Prop :=
  ∃ c, Merge (book f) b c ∧ remap c f = some xs ∧ bs.mapM (rename (relabel b c)) = some ys

/-- 严格界只比较同一册下的字母列。 -/
def Strict (b : Books) (bs : Blocks) : Prop :=
  ∀ f, R5ZRaiseHighY.Used b bs f → ∀ xs ys, JointPrice f b bs xs ys → xs < ys

theorem JointPrice.unique {zs ts : Blocks} (a : JointPrice f b bs xs ys)
    (k : JointPrice f b bs zs ts) : xs = zs ∧ ys = ts := by
  obtain ⟨_,i,l,r⟩ := a
  obtain ⟨_,j,s,t⟩ := k
  obtain rfl := i.unique j
  exact ⟨Option.some.inj (l.symm.trans s),Option.some.inj (r.symm.trans t)⟩

/-- 同一结果也由真实的整批计价给出，并能在该册下分别反读。 -/
structure Compared (f : Word) (b : Books) (bs : Blocks) (w : Word) (xs ys : Blocks) : Prop where
  run : joint f w = some (xs,ys)
  price : JointPrice f b bs xs ys
  left : Raised (common f w) f xs
  right : Mapped b (common f w) bs w ys
  lt : f < w ↔ xs < ys
  eq : f = w ↔ xs = ys
  gt : w < f ↔ ys < xs

theorem compare (p : Candidate b bs w) (h : RealHead f) : ∃ xs ys, Compared f b bs w xs ys := by
  have e := merge p h
  obtain ⟨_,g,k⟩ := batch (together p h)
  obtain ⟨_,_,rfl,l,r⟩ := split k
  obtain ⟨xs,a,t⟩ := R5ZRaiseJointY.mount h e.left l
  obtain ⟨ys,d,v⟩ := R5ZRaiseExactY.mount p e.right r
  obtain ⟨j,y,z⟩ := v.compare t
  refine ⟨_,_,?_,⟨_,e,t.mapped,v.mapped⟩,t,v,j,y,z⟩
  simp only [joint,g,Option.bind_eq_bind,Option.bind_some,l.length_eq,List.take_left,List.drop_left,a,d];rfl

theorem joint_iff (p : Candidate b bs w) (h : RealHead f) :
    JointPrice f b bs xs ys ↔ joint f w = some (xs,ys) := by
  obtain ⟨_,_,a⟩ := R5ZRaiseExactY.compare p h
  constructor
  · intro j;obtain ⟨rfl,rfl⟩ := a.price.unique j;exact a.run
  intro j;obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (a.run.symm.trans j));exact a.price

theorem order (p : Candidate b bs w) (h : RealHead f) (j : JointPrice f b bs xs ys) :
    (f < w ↔ xs < ys) ∧ (f = w ↔ xs = ys) ∧ (w < f ↔ ys < xs) := by
  obtain ⟨_,_,a⟩ := R5ZRaiseExactY.compare p h
  obtain ⟨rfl,rfl⟩ := a.price.unique j
  exact ⟨a.lt,a.eq,a.gt⟩

/-- 整个输入合格即可保证每次比较有唯一结果。 -/
theorem Input.pair (i : Input b bs) (h : RealHead f) :
    ∃! t : Blocks × Blocks, JointPrice f b bs t.1 t.2 := by
  obtain ⟨_,p,_⟩ := i.candidate
  obtain ⟨xs,ys,k⟩ := R5ZRaiseExactY.compare p h
  refine ⟨(xs,ys),k.price,fun t j => ?_⟩
  exact Prod.ext (j.unique k.price).1 (j.unique k.price).2

theorem Input.joint (i : Input b bs) (m : f ∈ b.high) :
    ∃! t : Blocks × Blocks, JointPrice f b bs t.1 t.2 := i.pair (i.tables.real _ m)

theorem Input.merge (i : Input b bs) (h : RealHead f) : ∃! c, Merge (book f) b c := by
  obtain ⟨_,p,_⟩ := i.candidate
  have e := R5ZRaiseExactY.merge p h
  exact ⟨_,e,fun _ t => t.unique e⟩
end R5ZRaiseExactY
