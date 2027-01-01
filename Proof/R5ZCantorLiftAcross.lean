import R5ZCantorLiftPass
/-! Both directions use their own true traversal budgets. The target cover
    follows from the source cover, not from any postulated target input. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries.LiftRun
open Named (Books heads Rising)
variable {α β : Type} [LinearOrder α] [LinearOrder β] {A : LiftRun α} {D : LiftRun β}
variable {N : Names α} {M : Names β} {S H : α → Prop} {T J : β → Prop}
variable {b : Books α α} {w : List α} {c : Books β β} {v : List β}
variable {f : α → Option β} {g : β → Option α}

theorem Rows.cover (a : A.site.Source N S H) (d : D.site.Source M T J)
    (p : A.site.Support S) (q : D.site.Support T) (s : A.Cover N S H b w)
    (low : Tagged A.site.c b.old) (k : A.Checks D J f b w) (r : Rows A D N M T f w)
    (e : A.transfer D f b w = some (c,v)) : D.Cover M T J c v := by
  obtain ⟨o,h,m⟩ := transfer_iff.mp e
  have i : Named.Respect M f (A.site.c.moveSmall D.site.c) b := by
    refine ⟨fun x l y n => k.lt _ (.inl l) _ (.inl n),?_,?_⟩
    · intro x l y n z u t j g
      obtain ⟨_,rfl⟩ := low _ l
      obtain ⟨_,rfl⟩ := low _ n
      rw [a.ready.toCorrect.move_tag] at j g
      rw [← Option.some.inj j,← Option.some.inj g]
      exact d.ready.tag_order (a.ready.tag_order.lt_iff_lt.mp z)
    intro x l y g
    obtain ⟨_,rfl⟩ := low _ l
    rw [a.ready.toCorrect.move_tag] at g
    rw [← Option.some.inj g,d.ready.tag,Small.epsilon]
  have j := i.replacement d.ready s.old s.high (Named.Books.translated.mpr ⟨h,o⟩)
  refine ⟨j.newOld,j.newHigh,?_,?_,mapped_desc s.desc m (r.rising a d p s k),?_⟩
  · intro t n
    obtain ⟨_,l,u⟩ := Table.memberRight (Table.map_iff.mp h) n
    exact (k.real _ (.inl l) _ u).1
  · intro t n
    obtain ⟨_,l,u⟩ := Table.memberRight (Table.map_iff.mp m) n
    exact (r _ l _ u).1
  intro z
  rw [← (Table.map_iff.mp o).length_eq,← (Table.map_iff.mp h).length_eq]
  exact r.full a d p q s k m z

theorem Rows.back (a : A.site.Source N S H) (d : D.site.Source M T J)
    (p : A.site.Support S) (s : A.Cover N S H b w) (low : Tagged A.site.c b.old)
    (r : Rows A D N M T f w) (e : A.transfer D f b w = some (c,v))
    (ret : ∀ h, A.Calls b w h → ∀ t, f h = some t → g t = some h) :
    D.transfer A g c v = some (b,w) := by
  obtain ⟨o,h,m⟩ := transfer_iff.mp e
  apply transfer_iff.mpr
  refine ⟨(R5ZTipTails.move_indices a.ready.toCorrect d.ready.toCorrect low o).2.1,
    Table.reverse_map h (fun _ u => ret _ (.inl u)),Table.reverse_map m ?_⟩
  intro x i y k
  obtain ⟨j,t⟩ := r _ i _ k
  exact t.back a d (s.supply _ i) j (s.tails a p i) (fun _ u => ret _ (.inr ⟨_,i,u⟩))
end R5Z.Cantor.Queries.LiftRun
