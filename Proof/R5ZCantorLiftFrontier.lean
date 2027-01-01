import R5ZCantorLiftExecution
/-! Two initial segments of the stable suborders. No closure under changing
    the indices is imposed on either segment. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
variable {α β : Type} [LinearOrder α] [LinearOrder β]

structure Initial (S U : α → Prop) : Prop where
  mem : ∀ {x}, U x → S x
  lower : ∀ {x z}, U x → S z → z < x → U z

structure First (S U : α → Prop) (x : α) : Prop where
  live : S x
  fresh : ¬ U x
  earlier : ∀ z, S z → z < x → U z

structure Pair (F : Face α) (G : Face β) (S : α → Prop) (T : β → Prop)
    (f : α → Option β) (g : β → Option α) (U : α → Prop) (V : β → Prop) : Prop where
  left : Initial S U
  right : Initial T V
  send : Segment F G U V f
  back : Segment G F V U g
  undo : Returns U f g
  redo : Returns V g f

variable {S U : α → Prop} {T V : β → Prop} {F : Face α} {G : Face β}
  {f : α → Option β} {g : β → Option α} {x : α} {y : β}

theorem First.above (h : First S U x) (i : Initial S U) {z} (l : U z) : z < x := by
  rcases lt_trichotomy z x with p|p|p
  · exact p
  · exact False.elim (h.fresh (p ▸ l))
  exact False.elim (h.fresh (i.lower l h.live p))

theorem First.add (h : First S U x) (i : Initial S U) : Initial S (fun z => U z ∨ z=x) := by
  refine ⟨fun l => l.elim (fun u => i.mem u) (fun e => e.symm ▸ h.live),?_⟩
  rintro z w (l|rfl) v p
  · exact .inl (i.lower l v p)
  exact .inl (h.earlier w v p)

theorem Pair.flip (a : Pair F G S T f g U V) : Pair G F T S g f V U :=
  ⟨a.right,a.left,a.back,a.send,a.redo,a.undo⟩

structure Image (S : α → Prop) (U : α → Prop) (x : α) : Prop where
  live : S x
  above : ∀ z, U z → z < x

theorem Image.outside (a : Image S U x) : ¬ U x := fun i => lt_irrefl _ (a.above x i)

theorem First.le (h : First S U x) {u} (v : Image S U u) : x ≤ u :=
  le_of_not_gt fun l => v.outside (h.earlier _ v.live l)

theorem Pair.advance (a : Pair F G S T f g U V) (h : First S U x) (k : First T V y)
    (e : f x = some y) (w : Tracks F G x y) :
    Segment F G (fun z => U z ∨ z=x) (fun z => V z ∨ z=y) f := by
  constructor
  · rintro z (u|rfl)
    · obtain ⟨t,q,p,r⟩ := a.send.out z u
      exact ⟨t,q,.inl p,r⟩
    exact ⟨_,e,.inr rfl,w⟩
  rintro z (u|rfl) z' (v|rfl) l t t' r r'
  · exact a.send.lt z u z' v l t t' r r'
  · rw [Option.some.inj (r'.symm.trans e)]
    exact k.above a.right (a.send.result u r).1
  · exact False.elim (lt_asymm l (h.above a.left v))
  exact False.elim (lt_irrefl _ l)

theorem extend_inverse {α β : Type} {f : α → Option β} {g : β → Option α} {U : α → Prop}
    {x : α} {y : β} (r : Returns U f g) (e : f x = some y) (d : g y = some x) :
    Returns (fun z => U z ∨ z=x) f g := by
  rintro z (v|rfl) t k
  · exact r _ v t k
  rw [Option.some.inj (k.symm.trans e)]; exact d

theorem Pair.add (a : Pair F G S T f g U V) (h : First S U x) (k : First T V y)
    (e : f x = some y) (d : g y = some x) (p : Tracks F G x y) (q : Tracks G F y x) :
    Pair F G S T f g (fun z => U z ∨ z=x) (fun z => V z ∨ z=y) :=
  ⟨h.add a.left,k.add a.right,a.advance h k e p,a.flip.advance k h d q,
    extend_inverse a.undo e d,extend_inverse a.redo d e⟩
end R5Z.Cantor.Queries.LiftRun.Frontier
