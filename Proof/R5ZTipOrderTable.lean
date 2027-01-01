import R5ZTipOrderBridge

namespace R5ZTipOrder
open R5ZTipStruct (Tip Packet collect)
open R5Z.Cantor
variable {X Z : Type} [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z]
  {A : Book X} {B : Book Z} {G : X → Z → Prop} {m n : ℕ}
  {x c : X} {y d : Z} {w u : List (Packet X)} {v z : List (Packet Z)}
  {as cs l : List (Tip X)} {bs ds t : List (Tip Z)}
  {R : Tip X → Tip Z → Prop}

def Preserves {U V : Type} (r : U → U → Prop) (s : V → V → Prop) (E : U → V → Prop) :=
  ∀ ⦃a b c d⦄, E a b → E c d → Same r s a c b d

theorem extend (q : Preserves (tips A.side) (tips B.side) R) (e : List.Forall₂ R as bs)
    (f : List.Forall₂ R l t) (i : as ⊆ l) : Extends as bs l t ∧ bs ⊆ t := by
  have pair (a b) (h : R a b) (g : a ∈ as) : ∃ j : ℕ, l[j]? = some a ∧ t[j]? = some b := by
    obtain ⟨j,k,rfl⟩ := List.mem_iff_getElem.mp (i g)
    have n : j < t.length := f.length_eq ▸ k
    have z := (q ((List.forall₂_iff_get.mp f).2 j k n) h).2.mp rfl
    exact ⟨j,List.getElem?_eq_getElem k,(List.getElem?_eq_getElem n).trans (congrArg some z)⟩
  constructor
  · intro j a b h g
    obtain ⟨k,rfl⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨r,rfl⟩ := List.getElem?_eq_some_iff.mp g
    exact pair _ _ ((List.forall₂_iff_get.mp e).2 _ k r) (List.getElem_mem k)
  intro b h
  obtain ⟨a,g,p⟩ := Table.memberRight e h
  obtain ⟨_,_,k⟩ := pair _ _ p g
  exact List.mem_of_getElem? k

theorem table (q : Preserves (tips A.side) (tips B.side) R) (e : List.Forall₂ R as bs)
    (f : List.Forall₂ R cs ds) (a : as ⊆ A.pool) (b : bs ⊆ B.pool)
    (c : cs ⊆ A.pool) (d : ds ⊆ B.pool) :
    ∃ l t, A.Ordered l ∧ B.Ordered t ∧ List.Forall₂ R l t ∧ as ⊆ l ∧ cs ⊆ l := by
  obtain ⟨l,run,o,nd,u⟩ := (localOrder A.native.sound A.good).atoms (List.append_subset.mpr ⟨a,c⟩)
  have i : as ⊆ l := fun _ h => (u _).mpr (List.mem_append_left _ h)
  have j : cs ⊆ l := fun _ h => (u _).mpr (List.mem_append_right _ h)
  have h : ∀ x ∈ l, ∃ y ∈ B.pool, R x y := by
    intro x k
    rcases List.mem_append.mp ((u _).mp k) with m|m
    · obtain ⟨y,n,r⟩ := Table.memberLeft e m;exact ⟨y,b n,r⟩
    obtain ⟨y,n,r⟩ := Table.memberLeft f m;exact ⟨y,d n,r⟩
  have g : A.Ordered l := ⟨fun _ k => List.append_subset.mpr ⟨a,c⟩ ((u _).mp k),
    o.imp (fun w => (lt_iff A.side).mp w)⟩
  suffices ∃ t, B.Ordered t ∧ List.Forall₂ R l t by
    obtain ⟨t,k,r⟩ := this;exact ⟨l,t,g,k,r,i,j⟩
  have p := g.2
  clear i j g u o run nd
  induction l with
  | nil => exact ⟨[],⟨List.nil_subset _,.nil⟩,.nil⟩
  | cons x l ih =>
    obtain ⟨y,k,r⟩ := h _ (.head _)
    obtain ⟨m,n⟩ := List.pairwise_cons.mp p
    obtain ⟨t,⟨s,o⟩,z⟩ := ih (fun _ f => h _ (.tail _ f)) n
    refine ⟨y::t,⟨List.cons_subset.mpr ⟨k,s⟩,List.pairwise_cons.mpr ⟨?_,o⟩⟩,.cons r z⟩
    intro v w
    obtain ⟨_,t',r'⟩ := Table.memberRight z w
    exact (q r r').1.mp (m _ t')

theorem Book.raise (a : A.Admits m x w) (h : m ≤ n) : A.Admits n x w :=
  ⟨{ a.1 with old := fun i e => (a.1.old i e).trans_le h },a.2⟩

theorem Repaint.common (a : Repaint A B G m x w y v as bs)
    (q : Preserves (tips A.side) (tips B.side) R) (e : List.Forall₂ R as bs)
    (h : A.Ordered l) (j : B.Ordered t) (r : List.Forall₂ R l t) (i : as ⊆ l) (f : m ≤ n) :
    ∃ p z, A.Image n l x w p ∧ B.Image n t y v z ∧ G p z := by
  obtain ⟨u,s⟩ := extend q e r i
  obtain ⟨p,g⟩ := Book.image h (Book.raise a.src f) (fun _ k => i ((a.left _).mpr k))
  obtain ⟨z,b⟩ := Book.image j (Book.raise a.dst f) (fun _ k => s ((a.right _).mpr k))
  exact ⟨p,z,g,b,a.natural l t h j r.length_eq u n f p z g b⟩

theorem joint (a : Repaint A B G m x w y v as bs) (b : Repaint A B G n c u d z cs ds)
    (g : Preserves (· < ·) (· < ·) G) (q : Preserves (tips A.side) (tips B.side) R)
    (e : List.Forall₂ R as bs) (f : List.Forall₂ R cs ds) :
    (Even A.side (packets A.side) x c w u ↔ Even B.side (packets B.side) y d v z) ∧
      ((x = c ∧ w = u) ↔ (y = d ∧ v = z)) := by
  obtain ⟨l,t,h,j,r,i,k⟩ := table q e f
    (fun _ m => a.src.1.covers ((a.left _).mp m)) (fun _ m => a.dst.1.covers ((a.right _).mp m))
    (fun _ m => b.src.1.covers ((b.left _).mp m)) (fun _ m => b.dst.1.covers ((b.right _).mp m))
  obtain ⟨_,_,p,s,o⟩ := a.common q e h j r i (le_max_left m n)
  obtain ⟨_,_,p',s',o'⟩ := b.common q f h j r k (le_max_right m n)
  have L := Book.image_same h p p'
  have M := Book.image_same j s s'
  exact ⟨L.1.trans ((g o o').1.trans M.1.symm),
    by simpa only [Prod.mk.injEq] using L.2.trans ((g o o').2.trans M.2.symm)⟩
end R5ZTipOrder
