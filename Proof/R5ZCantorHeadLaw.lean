import R5ZCantorHeadCompare
/-! Discharge both letter obligations, including inverse on the used answers only. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Cantor.Queries.Face
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : Face α} {B : Face β} {N : Names α} {M : Names β}
variable {d : α} {g f : α → Option β} {j : β → Option α}
variable (a : A.Model N) (b : B.Model M) (c : A.Core B g) (n : A.Natural B g)
include a b c n

theorem single (v : A.real d) (p : On N M f (A.q.support d)) :
    ∃ y, A.q.applyBlock (A.alphabet B g) f d = some y ∧ Output A B g f d y := by
  obtain ⟨ys,l⟩ := p.complete
  obtain ⟨y,e,_⟩ := through a b c n v (a.law.valid _ v) (fun _ m => m) p l
  exact ⟨y,e.eval b,e⟩

theorem law : BlockLaw A.q N A.real B.q M B.real (A.alphabet B g) := by
  constructor
  · intro d v f p
    obtain ⟨y,e,h⟩ := single a b c n v p
    exact ⟨_,e,h.real,fun _ t => Table.memberRight (Table.map_iff.mp h.names) t⟩
  intro d e u v k f p x y i j
  obtain ⟨zs,w0,l0,r0⟩ := Reletter.common a.ready (A.q.support d) (A.q.support e)
    (fun _ m => (p.values _ m).1)
  let xs := zs.filter (· ∈ A.q.support d ++ A.q.support e)
  have sub : xs ⊆ zs := fun _ m => (List.mem_filter.mp m).1
  have h : xs ⊆ A.q.support d ++ A.q.support e :=
    fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  have l : A.q.support d ⊆ xs := fun _ m =>
    List.mem_filter.mpr ⟨l0 m,decide_eq_true (List.mem_append_left _ m)⟩
  have r : A.q.support e ⊆ xs := fun _ m =>
    List.mem_filter.mpr ⟨r0 m,decide_eq_true (List.mem_append_right _ m)⟩
  have w : Table.Valid N.score xs := ⟨w0.order.sublist (List.filter_sublist),
    fun _ m => w0.fixed _ (sub m),fun _ m _ j => w0.rank _ (sub m) _ (sub j)⟩
  obtain ⟨ys,t⟩ := (p.sub h).complete
  obtain ⟨x',a',m⟩ := through a b c n u w l ((p.sub h).sub l) t
  obtain ⟨y',b',o⟩ := through a b c n v w r ((p.sub h).sub r) t
  obtain rfl := Option.some.inj (i.symm.trans (a'.eval b))
  obtain rfl := Option.some.inj (j.symm.trans (b'.eval b))
  exact compare a b c u v k w l r (p.sub h) t m o

theorem recover (r : A.Undo g j) :
    Retract A.q N A.real B.q M (A.alphabet B g) (B.alphabet A j) := by
  intro d v f p y e k s
  obtain ⟨x,i,h⟩ := single a b c n v p
  obtain rfl := Option.some.inj (e.symm.trans i)
  apply Output.eval a
  refine ⟨v,Table.reverse_map h.names s,?_⟩
  obtain ⟨t,l,u,z,_⟩ := a.law.numbered a.ready.toCorrect v (a.law.valid _ v) (fun _ m => m)
  obtain ⟨w,t',_⟩ := c.out t ⟨u,z⟩
  have eq : A.dense d = some t := l
  rw [← h.commutes,eq,Option.bind_some,t',Option.bind_some,r _ ⟨u,z⟩ _ t']

theorem pair (k : B.Core A j) (t : B.Natural A j) (r : A.Undo g j) :
    Pair A.q N A.real B.q M B.real (A.alphabet B g) (B.alphabet A j) :=
  ⟨law a b c n,law b a k t,recover a b c n r⟩
end R5Z.Cantor.Queries.Face
