import R5ZCantorResolve
/-! Commutation of joint name assignment with the translation of every actual leaf. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.Cantor.Codec
open R5Z.Cantor.Small (Label score limit)
open R5Z.Cantor.Table (Parallel compress)
open Ordinal hiding zero
open scoped Ordinal
variable {α β : Type} {C : Codec α} {D : Codec β} {N : Names α} {M : Names β}
variable {xs : List α} {ys : List β} {f : α → Option β} {x : α} {y : β}

def move (C : Codec α) (D : Codec β) (f : α → Option β) (x : α) : Option β :=
  (changeNames f (C.read x)).map D.write

def Keeps (N : Names α) (M : Names β) (f : α → Option β) : Prop :=
  ∀ x y, f x = some y → N.score x = M.score y

namespace Correct
variable (p : C.Correct N) (q : D.Correct M)

theorem apply_move (q : D.Correct M) {z : M.point}
    (h : Across (fun a b => f a = some b) (C.read x).term (D.read (M.raw z)).term) :
    C.move D f x = some (M.raw z) := by
  obtain ⟨a,g,k⟩ := change_iff.mpr (h.execute (fun _ _ e => e) (C.read x).bound)
  have u : Normal M.score a.term := k.symm ▸ (q.read z).1
  obtain ⟨b,w,m⟩ := q.write a u
  have e : b = z := M.unique (m.trans ((congrArg (val M.score) k).trans (q.read z).2))
  exact Option.map_eq_some_iff.mpr ⟨_,g,w.trans (congrArg _ e)⟩

include p q in
theorem moved (k : Keeps N M f) {a : N.point} (g : C.move D f (N.raw a) = some y) :
    ∃ b : M.point, M.raw b = y ∧ M.rank b = N.rank a ∧
      Across (fun x y => f x = some y) (C.read (N.raw a)).term (D.read y).term := by
  obtain ⟨u,m,rfl⟩ := Option.map_eq_some_iff.mp g
  have j : run f (C.read (N.raw a)).budget (C.read (N.raw a)).term = some u.term :=
    change_iff.mp ⟨_,m,rfl⟩
  have h := normal k j (p.read a).1
  obtain ⟨b,w,l⟩ := q.write _ h
  exact ⟨b,w.symm,l.trans ((evaluation k j).1.symm.trans (p.read a).2),by
    rw [q.fixed_write h];exact Across.change m⟩

include p q in
theorem replay {a : N.point} (k : Keeps N M f) (g : C.move D f (N.raw a) = some y)
    {b : β → Option α} (u : ∀ i j, f i = some j → b j = some i) :
    D.move C b y = some (N.raw a) := by
  obtain ⟨_,_,_,z⟩ := p.moved q k g
  exact p.apply_move (z.reverse.sub fun i j h => u j i h)
end Correct

variable [LinearOrder α] [LinearOrder β]

omit [LinearOrder β] in
theorem move_iff : (∃ ys, xs.mapM (C.move D f) = some ys) ↔
    ∃ es, (C.directory xs).mapM f = some es := by
  rw [Table.map_all,Table.map_all]
  have r (x : α) : (∃ y, C.move D f x = some y) ↔
      ∀ e ∈ leaves (C.read x).term, ∃ b, f e = some b := by
    rw [← accepts]
    simp [move,Option.map_eq_some_iff]
  constructor
  · intro p e m
    obtain ⟨a,h,b⟩ := Table.inside.mp m
    obtain ⟨x,v,rfl⟩ := List.mem_map.mp h
    exact (r x).mp (p _ v) _ b
  intro q x v
  exact (r x).mpr (fun _ b => q _ (Table.inside.mpr ⟨_,List.mem_map_of_mem v,b⟩))

namespace Ready
variable (p : C.Ready N) (q : D.Ready M) (n : Native N xs) (k : Keeps N M f)
  (g : xs.mapM (C.move D f) = some ys)
include p q n k g

theorem target : Native M ys := by
  intro y m
  obtain ⟨x,h,r⟩ := Table.memberRight (Table.map_iff.mp g) m
  obtain ⟨a,rfl⟩ := n x h
  obtain ⟨b,w,_⟩ := p.toCorrect.moved q.toCorrect k r
  exact ⟨b,w⟩

theorem target_member (b : β) : b ∈ D.directory ys ↔ ∃ a ∈ C.directory xs, f a = some b := by
  constructor
  · intro m
    obtain ⟨u,h,t⟩ := Table.inside.mp m
    obtain ⟨y,l,rfl⟩ := List.mem_map.mp h
    obtain ⟨x,v,r⟩ := Table.memberRight (Table.map_iff.mp g) l
    obtain ⟨z,rfl⟩ := n x v
    obtain ⟨_,_,_,c⟩ := p.toCorrect.moved q.toCorrect k r
    obtain ⟨a,i,e⟩ := c.reverse.each t
    exact ⟨_,Table.inside.mpr ⟨_,List.mem_map_of_mem v,i⟩,e⟩
  rintro ⟨a,m,e⟩
  obtain ⟨u,h,t⟩ := Table.inside.mp m
  obtain ⟨x,l,rfl⟩ := List.mem_map.mp h
  obtain ⟨y,v,r⟩ := Table.memberLeft (Table.map_iff.mp g) l
  obtain ⟨z,rfl⟩ := n x l
  obtain ⟨_,_,_,c⟩ := p.toCorrect.moved q.toCorrect k r
  obtain ⟨b',i,j⟩ := c.each t
  obtain rfl := Option.some.inj (e.symm.trans j)
  exact Table.inside.mpr ⟨_,List.mem_map_of_mem v,i⟩

theorem aligned : (C.directory xs).mapM f = some (D.directory ys) := by
  obtain ⟨bs,h⟩ := (move_iff (D:=D) (C:=C) (xs:=xs) (f:=f)).mp ⟨_,g⟩
  have s := (p.valid n).order
  have r := (q.valid (p.target q n k g)).order
  have e : Parallel f (C.directory xs) bs := Table.map_iff.mp h
  have valid := p.valid n
  have sorted : bs.Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j a b l
    have a' : i < (C.directory xs).length := e.length_eq.symm ▸ a
    have b' : j < (C.directory xs).length := e.length_eq.symm ▸ b
    have u := (List.forall₂_iff_get.mp e).2 i a' a
    have v := (List.forall₂_iff_get.mp e).2 j b' b
    have m := List.getElem_mem a'
    have o := List.getElem_mem b'
    have le := (valid.rank _ m _ o).mp (List.pairwise_iff_getElem.mp s i j a' b' l)
    have d := k _ _ u
    have t := k _ _ v
    simp only [List.get_eq_getElem] at d t
    rw [d,t] at le
    have left := valid.fixed _ m
    have right := valid.fixed _ o
    rw [d] at left;rw [t] at right
    exact of_decide_eq_true ((q.lt _ _ left right).mpr le)
  have same : bs = D.directory ys := by
    apply sorted.eq_of_mem_iff r
    intro b
    rw [p.target_member q n k g]
    constructor
    · exact Table.memberRight e
    rintro ⟨a,m,u⟩
    obtain ⟨_,i,v⟩ := Table.memberLeft e m
    rwa [Option.some.inj (u.symm.trans v)]
  rw [h,same]

end Ready
end R5Z.Cantor.Codec
