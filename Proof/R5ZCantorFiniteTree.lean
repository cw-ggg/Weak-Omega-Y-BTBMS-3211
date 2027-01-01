import R5ZCantorTreeExchange
/-! The finite branch of head transport calls `moveSmall` only on genuine finite names. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Named
open R5Z.Cantor.Small (limit)
open Ordinal hiding zero
open scoped Ordinal
variable {H J α β : Type} [LinearOrder H] [LinearOrder J] [LinearOrder α] [LinearOrder β]
variable {C : Codec α} {D : Codec β} {N : Names α} {M : Names β}
variable {ts : List (Named H α)} {rs : List (Named J β)} {n : ℕ}
variable {f : H → Option J} {f' : J → Option H}

def SmallTails (N : Names α) (ts : List (Named H α)) :=
  ∀ x ∈ ts.flatMap values, N.score x < limit

theorem indexed_leaves (p : C.Ready N) (s : Input N n ts) :
    SmallTails N ts ↔ ∀ x ∈ (books C n ts).old, ∃ i, x = C.tag i ∧ C.index x = some i := by
  rw [(covers p s).old]
  exact p.safe_directory s.native

theorem finite_names (p : C.Ready N) (q : D.Ready M) (s : Input N n ts)
    (h : SmallTails N ts) (u : Rising f (books C n ts).high) :
    Respect M f (C.moveSmall D) (books C n ts) ∧
    Undo (C.moveSmall D) (D.moveSmall C) (books C n ts).old ∧
    ∀ x ∈ (books C n ts).old, ∃ y, C.moveSmall D x = some y := by
  have l := (indexed_leaves p s).mp h
  refine ⟨⟨u,?_,?_⟩,?_,?_⟩
  · intro x m y k r a b e g
    obtain ⟨i,rfl,_⟩ := l x m
    obtain ⟨j,rfl,_⟩ := l y k
    rw [p.toCorrect.move_tag] at e g
    rw [← Option.some.inj e,← Option.some.inj g]
    exact q.tag_order (p.tag_order.lt_iff_lt.mp r)
  · intro x m y e
    obtain ⟨i,rfl,_⟩ := l x m
    rw [p.toCorrect.move_tag] at e
    rw [← Option.some.inj e,q.tag,Small.epsilon]
  · intro x m y e
    obtain ⟨i,rfl,_⟩ := l x m
    rw [p.toCorrect.move_tag] at e
    rw [← Option.some.inj e,q.toCorrect.move_tag]
  intro x m
  obtain ⟨i,rfl,_⟩ := l x m
  exact ⟨_,p.toCorrect.move_tag _ _⟩

theorem finite_domain (p : C.Ready N) (q : D.Ready M) (a : RawOrder N) (b : RawOrder M)
    (s : Admissible N n ts) (h : SmallTails N ts) (u : Rising f (books C n ts).high) :
    (∃ rs, across C D f (C.moveSmall D) n ts = some rs) ↔
    ∀ x ∈ ts.flatMap heads, ∃ y, f x = some y := by
  obtain ⟨z,_,w⟩ := finite_names p q s.toInput h u
  rw [across_iff p q a b s z,← (covers p s.toInput).old,and_iff_left w]

theorem finite_exchange (p : C.Ready N) (q : D.Ready M) (a : RawOrder N) (b : RawOrder M)
    (s : Admissible N n ts) (h : SmallTails N ts) (u : Rising f (books C n ts).high)
    (j : Undo f f' (books C n ts).high) (e : across C D f (C.moveSmall D) n ts = some rs) :
    Admissible M n rs ∧ SmallTails M rs ∧ ts.mapM (mapAt f (C.changeSmall D) n) = some rs ∧
    across D C f' (D.moveSmall C) n rs = some ts ∧ rs.mapM (mapAt f' (D.changeSmall C) n) = some ts ∧
    Equivalent C N D M (books C n ts) (books D n rs) ts rs := by
  obtain ⟨z,k,_⟩ := finite_names p q s.toInput h u
  obtain ⟨l,r,t,y,w⟩ := exchange p q a b s z j k e
  refine ⟨l,?_,(across_eq p q a b s z).symm.trans e,t,y,w⟩
  apply (indexed_leaves q l.toInput).mpr
  intro x m
  obtain ⟨c,g,d⟩ := Table.memberRight (Table.map_iff.mp (Books.translated.mp r).2) m
  obtain ⟨i,rfl,_⟩ := (indexed_leaves p s.toInput).mp h c g
  rw [p.toCorrect.move_tag] at d
  exact ⟨i,(Option.some.inj d).symm,by rw [← Option.some.inj d,q.index]⟩

end R5Z.Cantor.Named
