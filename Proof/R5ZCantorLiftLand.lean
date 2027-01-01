import R5ZCantorLiftSquare
/-! Transport the strict upper bound for every high name.  Only the left
    word has a real preimage when the target inequalities are established. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries.LiftRun
open Named (Books heads)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
variable {N : Names α} {M : Names β} {S : α → Prop} {T : β → Prop}
variable {b : Books α α} {w : List α} {c : Books β β} {v : List β}
variable {f : α → Option β} {g : β → Option α} {x : α} {y : β} {n : ℕ}

theorem land (a : Rules A F N S) (d : Rules D G M T)
    (z : Align A D F G N M S T (A.Level F n) (D.Level G n) f)
    (k : AcrossLT A D F G N S (A.Level F n) f) (sq : Square A D (A.Level F n) f)
    (i : A.Level F (n+1) x) (u : A.raise x = some (b,w))
    (e : A.transfer D f b w = some (c,v)) : D.Lands G.real c v := by
  have p := a.piece i u
  have old := (a.image b w p.cover).mp ⟨_,i.fin.1,u⟩
  apply (d.image c v (z.cover p e)).mpr
  intro j m
  obtain ⟨h,l,t⟩ := Table.memberRight (Table.map_iff.mp (transfer_iff.mp e).2.1) m
  have r := p.prior _ (.inl l)
  obtain ⟨b',w',o,s⟩ := old _ l
  obtain ⟨c',v',e',u'⟩ := sq _ r _ t _ _ o
  exact ⟨_,_,u',k _ _ _ _ (a.piece r.next o) p _ _ _ _ e' e s⟩

theorem compare_at (a : Rules A F N S) (d : Rules D G M T)
    (k : AcrossLT A D F G N S (A.Level F n) f) (sq : Square A D (A.Level F (n+1)) f)
    (i : A.Level F (n+1) x) (j : G.real y) (e : f x = some y)
    {x' : α} {y' : β} (i' : A.Level F (n+1) x') (j' : G.real y') (e' : f x' = some y')
    (l : x < x') : y < y' := by
  obtain ⟨b,w,u⟩ := a.total i.fin
  obtain ⟨b',w',u'⟩ := a.total i'.fin
  obtain ⟨c,v,o,h⟩ := sq _ i _ e _ _ u
  obtain ⟨c',v',o',h'⟩ := sq _ i' _ e' _ _ u'
  apply (d.compare _ _ j j' _ _ _ _ h h').mpr
  exact k _ _ _ _ (a.piece i u) (a.piece i' u') _ _ _ _ o o'
    ((a.compare _ _ i.fin.1 i'.fin.1 _ _ _ _ u u').mp l)
end R5Z.Cantor.Queries.LiftRun
