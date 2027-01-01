import R5ZCantorChargeOrder
/-! The two comparisons on actual head names, ordered children and native tails agree. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Cantor.Named
open R5Z.ChargeLabel (Layer Valid table)
open R5Z.Cantor.Small (score)
variable {H α : Type} [LinearOrder H] [LinearOrder α]
variable {C : Codec α} {N : Names α} {w : Books H α}
variable {s t : Named H α} {a b : Layer}

def RawOrder (N : Names α) := ∀ x y : N.point, N.rank x < N.rank y ↔ N.raw x < N.raw y

theorem words_order : RawOrder Y := R5Global.less

theorem forests_order : RawOrder B := R5TriProbe.compare

def Matched (C : Codec α) (N : Names α) (w : Books H α) (s : Named H α) (u : Layer) :=
  Assigned C w s u ∧ Codec.Native N (values s)

theorem Matched.unique (l : Matched C N w s a) (r : Matched C N w s b) : a = b :=
  Option.some.inj ((l.1.exec le_rfl).symm.trans (r.1.exec le_rfl))

theorem Matched.split {h : H} (l : Matched C N w (.node h s t) a) :
    ∃ i b c, a = .tree i b c ∧ Table.number w.high h = some i ∧
      Matched C N w s b ∧ Matched C N w t c := by
  obtain ⟨e,k⟩ := l
  cases e with
  | node g j z =>
    change Codec.Native N (values s ++ values t) at k
    exact ⟨_,_,_,rfl,g,⟨j,fun x m => k x (List.mem_append_left _ m)⟩,
      z,fun x m => k x (List.mem_append_right _ m)⟩

structure BookOrder (C : Codec α) (N : Names α) (w : Books H α) : Prop where
  correct : C.Correct N
  native : RawOrder N
  old : Table.Valid N.score w.old
  high : w.high.Pairwise (· < ·)

namespace BookOrder
variable (p : BookOrder C N w)
include p

theorem before (f : Before s t) (l : Matched C N w s a) (r : Matched C N w t b) :
    (table w.old.length).Lex a b := by
  induction f generalizing a b with
  | @low x y k =>
    obtain ⟨u,e⟩ := l.2 _ (List.mem_singleton_self _)
    obtain ⟨v,g⟩ := r.2 _ (List.mem_singleton_self _)
    subst x y
    have hu := p.correct.read u
    have hv := p.correct.read v
    cases l.1 with
    | @tail _ i a =>
      cases r.1 with
      | @tail _ j b =>
        apply Charge.Table.Lex.low
        change val score (number (parts i.term)) < val score (number (parts j.term))
        rw [(Table.compressed p.old hu.1 a).1.rebuild,(Table.compressed p.old hv.1 b).1.rebuild,
          ← (Table.joint p.old hu.1 hv.1 a b).1,hu.2,hv.2,p.native]
        exact k
  | enter =>
    obtain ⟨_,_,_,rfl,_⟩ := r.split
    cases l.1;exact .enter
  | head k =>
    obtain ⟨_,_,_,rfl,i,_⟩ := l.split
    obtain ⟨_,_,_,rfl,j,_⟩ := r.split
    exact .head ((Table.lookup_lt p.high ((Table.lookup p.high).mp i) ((Table.lookup p.high).mp j)).mpr k)
  | kids _ ih =>
    obtain ⟨_,_,_,rfl,i,u,_⟩ := l.split
    obtain ⟨_,_,_,rfl,j,v,_⟩ := r.split
    obtain rfl := Option.some.inj (i.symm.trans j)
    exact .kids (ih u v)
  | rest _ ih =>
    obtain ⟨_,_,_,rfl,i,u,x⟩ := l.split
    obtain ⟨_,_,_,rfl,j,v,y⟩ := r.split
    obtain rfl := Option.some.inj (i.symm.trans j)
    obtain rfl := u.unique v
    exact .rest (ih x y)

theorem order (l : Matched C N w s a) (r : Matched C N w t b)
    (x : Valid w.old.length a) (y : Valid w.old.length b) :
    Before s t ↔ (table w.old.length).val a < (table w.old.length).val b := by
  refine ⟨fun f => strict x y (p.before f l r),fun k => ?_⟩
  rcases trichotomy s t with u|rfl|u
  · exact u
  · exact (k.ne (congrArg _ (l.unique r))).elim
  exact (k.not_ge (strict y x (p.before u r l)).le).elim

end BookOrder
end R5Z.Cantor.Named
