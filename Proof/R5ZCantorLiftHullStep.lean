import R5ZCantorLiftHullPiece
/-! The nonstable step needs the head equations only off the stable suborder. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Z.Cantor.Queries.LiftRun.Hull
open Named (Books)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
variable {N : Names α} {M : Names β} {S P U : α → Prop} {T Q V : β → Prop}
variable {b : Books α α} {w : List α} {c : Books β β} {v : List β}
variable {f : α → Option β} {g : β → Option α} {x : α} {y : β} {n : ℕ}

def Recurs (A : LiftRun α) (D : LiftRun β) (F : Face α) (f : α → Option β) :=
  ∀ x, F.Fin x → A.stable x = false → f x = A.step D f f x

structure Result (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (P : α → Prop) (Q : β → Prop) (f : α → Option β) (g : β → Option α) : Prop where
  seg : Segment F G P Q f
  ret : Returns P f g
  st : A.Preserves D P f
  sq : A.Square D P f

omit [LinearOrder α] [LinearOrder β] in
theorem Recurs.apply (r : Recurs A D F f) (i : F.Fin x) (j : A.stable x = false)
    (u : A.raise x = some (b,w)) (e : A.transfer D f b w = some (c,v))
    (l : D.lower c v = some y) : f x = some y := by
  rw [r _ i j,step,if_neg (by simp [j]),u,Option.bind_some,act,e];exact l

theorem land (a : Rules A F N S) (d : Rules D G M T) (i : Basis A F N U)
    (z : Pass A D F G N M S T (A.Layer F U n) (D.Layer G V n) f)
    (sq : Square A D (A.Layer F U n) f) (l : A.Layer F U (n+1) x)
    (u : A.raise x = some (b,w)) (e : A.transfer D f b w = some (c,v)) : D.Lands G.real c v := by
  have p := i.piece a l u
  have old := (a.image b w p.cover).mp ⟨_,(i.level l).fin.1,u⟩
  apply (d.image c v (z.toAlign.cover p e)).mpr
  intro j m
  obtain ⟨h,l',t⟩ := Table.memberRight (Table.map_iff.mp (transfer_iff.mp e).2.1) m
  have r := p.prior _ (.inl l')
  obtain ⟨b',w',o,s⟩ := old _ l'
  obtain ⟨c',v',e',u'⟩ := sq _ r _ t _ _ o
  exact ⟨_,_,u',z.lt _ _ _ _ (i.piece a r.next o) p _ _ _ _ e' e s⟩

theorem join (a : Bridge A D F G N M S T) (i : Basis A F N U)
    (r : Recurs A D F f) (s : Recurs D A G g)
    (z : Pass A D F G N M S T (A.Layer F U n) (D.Layer G V n) f)
    (k : Result A D F G (A.Layer F U n) (D.Layer G V n) f g)
    (l : A.Layer F U (n+1) x) (j : A.stable x = false) (u : A.raise x = some (b,w)) :
    ∃ y c v, f x = some y ∧ D.Layer G V (n+1) y ∧ Tracks F G x y ∧ g y = some x ∧
      D.stable y = false ∧ A.transfer D f b w = some (c,v) ∧ D.raise y = some (c,v) := by
  have p := i.piece a.left l u
  have t := (i.level l).fin
  obtain ⟨c,v,e,_⟩ := z.toAlign.move a.inputs t u p
  obtain ⟨y,h,o⟩ := land a.left a.right i z k.sq l u e
  have neg : D.stable y = false := by
    by_contra! bad
    have back := (a.left.self _ t.1 _ _ u).mpr ((z.self _ _ p _ _ e).mpr
      ((a.right.self _ h _ _ o).mp (by simpa using bad)))
    simp [j] at back
  obtain ⟨m,q⟩ := z.toAlign.tracks p e t h (a.left.uses _ t.1 _ _ u) (a.right.uses _ h _ _ o)
  exact ⟨_,_,_,r.apply t j u e (a.right.lower _ h _ _ o),
    layer_succ.mpr (.inr ⟨m,neg,c,v,o,z.prior _ _ p _ _ e⟩),q,
    s.apply m neg o (z.toAlign.back p e k.ret) (a.left.lower _ t.1 _ _ u),neg,e,o⟩
end R5Z.Cantor.Queries.LiftRun.Hull
