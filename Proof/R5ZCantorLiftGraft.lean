import R5ZCantorLiftTree
/-! The target of a finite letter step is supplied. Its tree is precisely the
    transferred tree. The inverse uses the target's own traversal budget. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries.LiftRun
open Named (Books heads height values mapAt Admissible books SmallTails Rising)
variable {α β : Type} [LinearOrder α] [LinearOrder β] {A : LiftRun α} {D : LiftRun β}
variable {N : Names α} {M : Names β} {S H : α → Prop} {T J : β → Prop}
variable {x : α} {y : β} {f : α → Option β} {g : β → Option α}

structure Row (A : LiftRun α) (D : LiftRun β) (N : Names α) (M : Names β)
    (f : α → Option β) (x : α) (y : β) : Prop where
  applied : mapAt f (A.site.c.changeSmall D.site.c) (A.site.size x) (A.site.tree x) = some (D.site.tree y)
  same : Together A.site N D.site M f (A.site.size x) [A.site.tree x] [D.site.tree y]

theorem graft (a : A.site.Source N S H) (b : D.site.Source M T J)
    (i : D.site.Graft M T J) (empty : A.site.Empty D.site) (v : S x)
    (l : SmallTails N [A.site.tree x]) (u : Rising f (heads (A.site.tree x)))
    (r : ∀ h ∈ heads (A.site.tree x), ∀ t, f h = some t → J t)
    (e : A.finite D f x = some y) : T y ∧ Row A D N M f x y := by
  obtain ⟨t,k,rfl⟩ := Option.map_eq_some_iff.mp e
  have p := a.good _ v
  have z := together a b p l (f:=f) (rs:=[t]) (by simpa using u)
    (by rw [List.mapM_cons,k,List.mapM_nil];rfl)
  have m : ∀ j ∈ heads t, J j := by
    intro h d
    have c := Named.covers b.ready z.good.toInput
    have q := Named.covers a.ready p.toInput
    obtain ⟨w,n,s⟩ := Table.memberRight (Table.map_iff.mp (Named.Books.translated.mp z.paired).1)
      ((c.high h).mpr (by simpa using d))
    exact r _ (by simpa using (q.high w).mp n) _ s
  obtain ⟨w,o⟩ := i _ (one_map (a.one _ v) (empty _) k) m _ z.good
  exact ⟨w,by rw [← o] at k z;exact ⟨k,z⟩⟩

theorem Row.back (a : A.site.Source N S H) (b : D.site.Source M T J)
    (v : S x) (w : T y) (z : Row A D N M f x y)
    (l : SmallTails N [A.site.tree x]) (u : Named.Undo f g (heads (A.site.tree x))) :
    D.finite A g y = some x := by
  have p := a.good _ v
  have c := Named.covers a.ready p.toInput
  have hi : Named.Undo f g (books A.site.c (A.site.size x) [A.site.tree x]).high :=
    fun h m => u h (by simpa using (c.high h).mp m)
  have lo : Named.Undo (A.site.c.moveSmall D.site.c) (D.site.c.moveSmall A.site.c)
      (books A.site.c (A.site.size x) [A.site.tree x]).old := by
    intro h m
    obtain ⟨j,rfl,_⟩ := (Named.indexed_leaves a.ready p.toInput).mp l h m
    intro d e
    rw [a.ready.toCorrect.move_tag] at e
    rw [← Option.some.inj e,b.ready.toCorrect.move_tag]
  have k := Named.Books.back z.same.paired hi lo
  have ret := z.same.common.reverse.direct b.ready.toCorrect a.ready.toCorrect k z.same.good.depth
  have d : mapAt g (D.site.c.changeSmall A.site.c) (A.site.size x) (D.site.tree y) = some (A.site.tree x) := by
    change [D.site.tree y].mapM (mapAt g (D.site.c.changeSmall A.site.c) (A.site.size x)) = some [A.site.tree x] at ret
    cases eq : mapAt g (D.site.c.changeSmall A.site.c) (A.site.size x) (D.site.tree y) <;> simp [eq] at ret
    exact ret ▸ rfl
  obtain ⟨_,s,t⟩ := z.same.common.shared
  have len := b.height_le w
  have dep := Named.all_height t.all s.all (n:=D.site.size y) (by simpa using len) _ List.mem_cons_self
  rw [finite,fixed_map len (z.same.good.depth _ List.mem_cons_self),d,Option.map_some,a.recover _ v _ dep]
end R5Z.Cantor.Queries.LiftRun
