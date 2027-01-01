import R5ZRaiseExactYJoint
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZRaiseExactY
open R5Z R5Z.Cantor R5Z.Cantor.Codec R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZZoneYRun R5ZYZone
open R5Z.Letter (Word Blocks Sorted Admissible)
open R5ZRaiseHighY (Tables Full Candidate)
open R5ZRaiseJointY
variable {b c : Books} {f w : Word} {bs ds xs ys : Blocks}
open R5ZRaiseHighY (Below Children StrictHigh used_iff)

/-- 不需要先有待验头，就能把全称检查化为对每个高名给出成功结果和严格界。 -/
theorem Input.strict_iff (i : Input b bs) : Strict b bs ↔
    ∀ f ∈ b.high, ∃ xs ys, JointPrice f b bs xs ys ∧ xs < ys := by
  constructor
  · intro k f m
    obtain ⟨⟨xs,ys⟩,t,_⟩ := i.joint m
    exact ⟨_,_,t,k _ ((used_iff i.full).mpr m) _ _ t⟩
  intro g f m xs ys p
  obtain ⟨_,_,j,a⟩ := g _ ((used_iff i.full).mp m)
  obtain ⟨rfl,rfl⟩ := j.unique p;exact a

theorem strict_iff (p : Candidate b bs w) : Strict b bs ↔ Below b w := by
  have i := of_candidate p
  rw [i.strict_iff]
  constructor
  · intro k f m
    obtain ⟨_,_,j,a⟩ := k _ m
    exact (R5ZRaiseExactY.order p (i.tables.real _ m) j).1.mpr a
  intro k f m
  obtain ⟨_,_,t⟩ := R5ZRaiseExactY.compare p (i.tables.real _ m)
  exact ⟨_,_,t.price,t.lt.mp (k _ m)⟩

theorem criterion (p : Candidate b bs w) :
    (RealHead w ↔ Strict b bs) ∧ (Children w ↔ Strict b bs) := by
  obtain ⟨j,a⟩ := R5ZRaiseHighY.criterion (of_candidate p).tables p
  have v := a.trans (strict_iff p).symm
  exact ⟨j.trans v,v⟩

theorem Input.strict_high (i : Input b bs) : Strict b bs ↔ StrictHigh b bs := by
  obtain ⟨_,p,_⟩ := i.candidate
  exact (R5ZRaiseExactY.strict_iff p).trans (R5ZRaiseHighY.strict_iff i.full p).symm

/-- 式 (3) 的实际书册版本。右边只提到输入和各高名共同重标后的字母列。 -/
theorem image_iff : (∃ w, RealHead w ∧ promote w = some (b,bs)) ↔ Input b bs ∧ Strict b bs := by
  rw [R5ZRaiseHighY.image_iff]
  constructor
  · rintro ⟨a,s,o,d,k⟩
    have i : Input b bs := ⟨a,s,o,d⟩
    exact ⟨i,i.strict_high.mpr k⟩
  rintro ⟨i,k⟩
  exact ⟨i.letters,i.sorted,i.tables,i.full,i.strict_high.mp k⟩

/-- 完整反装与式 (4)。 -/
theorem realize (i : Input b bs) (k : Strict b bs) :
    ∃! w, RealHead w ∧ book w = b ∧ promote w = some (b,bs) ∧ demote b bs = some w ∧
      (bs = [] ∨ Admissible bs) ∧ (∀ z, z ∈ supportLeaves w ↔
        z ∈ b.old ∨ ∃ f, R5ZRaiseHighY.Used b bs f ∧ z ∈ supportLeaves f) :=
  R5ZRaiseHighY.inverse i.letters i.sorted i.tables i.full (i.strict_high.mp k)

theorem reverse (h : RealHead w) (g : promote w = some (b,bs)) : demote b bs = some w := by
  obtain ⟨_,_,_,_,s⟩ := stage h
  obtain ⟨_,_,q,_,r,_⟩ := R5ZRaisedInsideY.result s
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (g.symm.trans q))
  exact r

theorem unique_image_iff : (∃! w, RealHead w ∧ promote w = some (b,bs)) ↔ Input b bs ∧ Strict b bs := by
  rw [←image_iff]
  refine ⟨fun h => h.exists,?_⟩
  rintro ⟨w,h,g⟩
  exact ⟨_,⟨h,g⟩,fun _ a => Option.some.inj ((reverse a.1 a.2).symm.trans (reverse h g))⟩

/-- 在 W(Z) 的实际有限表示上，只需逐高名比较。 -/
theorem Input.exact (i : Input b bs) : (∃! w, RealHead w ∧ promote w = some (b,bs)) ↔
    ∀ f ∈ b.high, ∃ xs ys, JointPrice f b bs xs ys ∧ xs < ys := by
  rw [unique_image_iff,and_iff_right i,i.strict_iff]

theorem Input.demote_iff (i : Input b bs) : (∃ w, demote b bs = some w ∧ RealHead w) ↔ Strict b bs := by
  obtain ⟨w,p,_⟩ := i.candidate
  rw [←(criterion p).1,p.inverse]
  simp

/-- 等号不可能造成拒绝。若实际高名与候选相同，则它本已是实头，
其实际高册中的每个头都应严格小于它。 -/
theorem Input.ne (i : Input b bs) (m : f ∈ b.high) (j : JointPrice f b bs xs ys) : xs ≠ ys := by
  obtain ⟨_,p,_⟩ := i.candidate
  intro k
  have h := i.tables.real _ m
  obtain rfl := (R5ZRaiseExactY.order p h j).2.1.mpr k
  rw [←p.actual] at m
  exact lt_irrefl _ (high_size h.1 m).2.1

/-- 拒绝时总有一枚实际高名给出严格反向比较。 -/
theorem Input.rejected (i : Input b bs) : (¬ ∃ w, RealHead w ∧ promote w = some (b,bs)) ↔
    ∃ f ∈ b.high, ∃ xs ys, JointPrice f b bs xs ys ∧ ys < xs := by
  rw [image_iff,and_iff_right i]
  constructor
  · intro n
    unfold Strict at n
    push Not at n
    obtain ⟨f,u,xs,ys,g,l⟩ := n
    have m := (used_iff i.full).mp u
    exact ⟨_,m,_,_,g,lt_of_le_of_ne l (i.ne m g).symm⟩
  rintro ⟨_,m,_,_,g,l⟩ k
  exact l.asymm (k _ ((used_iff i.full).mpr m) _ _ g)
end R5ZRaiseExactY
