import R5ZCantorRealize
/-! Promote on one side, change the finite indices, then demote with the translated names. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Cantor.Named
open R5Z.ChargeLabel (Layer Valid budget table)
variable {H J α β : Type} [LinearOrder H] [LinearOrder J] [LinearOrder α] [LinearOrder β]
variable {C : Codec α} {D : Codec β} {N : Names α} {M : Names β}
variable {w : Books H α} {v : Books J β} {us : List Layer} {ts : List (Named H α)}
variable {rs : List (Named J β)} {n : ℕ}

def switchTo (C : Codec α) (D : Codec β) (v : Books J β) (n : ℕ) (ts : List (Named H α)) := do
  let xs ← promote C n ts
  let ys ← xs.mapM (C.changeSmall D)
  demote D v ys

structure Equivalent (C : Codec α) (N : Names α) (D : Codec β) (M : Names β)
    (w : Books H α) (v : Books J β) (ts : List (Named H α)) (rs : List (Named J β)) : Prop where
  sizes : w.old.length = v.old.length
  counts : w.high.length = v.high.length
  shared : ∃ us, Indexed C N w ts us ∧ Indexed D M v rs us

theorem Equivalent.reverse (e : Equivalent C N D M w v ts rs) : Equivalent D M C N v w rs ts := by
  obtain ⟨u,l,r⟩ := e.shared
  exact ⟨e.sizes.symm,e.counts.symm,_,r,l⟩

theorem Equivalent.execute (e : Equivalent C N D M w v ts rs) (p : C.Ready N) (q : D.Ready M)
    (a : RawOrder N) (b : RawOrder M) (s : Admissible N n ts) :
    switchTo C D v n ts = some rs ∧ Admissible M n rs ∧ books D n rs = v ∧
      (promote C n ts).bind (List.mapM (C.changeSmall D)) = promote D n rs := by
  obtain ⟨us,l,r⟩ := e.shared
  have f := l.fit p.toCorrect a s.depth s.ordered
  have g : Codec.Fits v.old.length (fuel C n ts) us := e.sizes ▸ f
  have d := all_height l.all r.all s.depth
  obtain ⟨xs,u⟩ := p.toCorrect.layers f
  obtain ⟨ys,j,k,_⟩ := p.toCorrect.change_layers f q.toCorrect u
  rw [e.sizes] at k
  have x : promote C n ts = some xs := (l.promote_eq p s.depth (fun u h => (f u h).2)).trans u
  have y : promote D n rs = some ys := (r.promote_eq q d (fun u h => (g u h).2)).trans k
  refine ⟨?_,r.admissible q.toCorrect b d g,r.exact_books q d,by rw [x,y,Option.bind_some,j]⟩
  change (promote C n ts).bind (fun zs => (zs.mapM (C.changeSmall D)).bind (demote D v)) = _
  rw [x,Option.bind_some,j,Option.bind_some]
  exact r.demote_all q.toCorrect g k

theorem switch_to (p : C.Ready N) (q : D.Ready M) (a : RawOrder N) (b : RawOrder M)
    (s : Admissible N n ts) (r : Replacement N M (books C n ts) v) :
    ∃ rs, switchTo C D v n ts = some rs ∧ Admissible M n rs ∧ books D n rs = v ∧
      switchTo D C (books C n ts) n rs = some ts ∧ Equivalent C N D M (books C n ts) v ts rs ∧
      (promote C n ts).bind (List.mapM (C.changeSmall D)) = promote D n rs := by
  obtain ⟨_,_,l⟩ := indexed p s.toInput
  obtain ⟨rs,h⟩ := l.realize p.toCorrect q.toCorrect r
  have e : Equivalent C N D M (books C n ts) v ts rs := ⟨r.sizes,r.counts,_,l,h⟩
  obtain ⟨f,g,j,k⟩ := e.execute p q a b s
  exact ⟨rs,f,g,j,(e.reverse.execute q p b a g).1,e,k⟩

end R5Z.Cantor.Named
