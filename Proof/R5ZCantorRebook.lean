import R5ZCantorPromote
/-! Reinstating a numbered layer with any two ordered tables of the original lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Cantor.Named
open R5Z.ChargeLabel (Layer Valid budget oldLeaves)
variable {H J α β : Type} [LinearOrder H] [LinearOrder J] [LinearOrder α] [LinearOrder β]
variable {C : Codec α} {D : Codec β} {N : Names α} {M : Names β}
variable {w : Books H α} {v : Books J β} {u : Layer} {s : Named H α} {t : Named J β}

structure Replacement (N : Names α) (M : Names β) (w : Books H α) (v : Books J β) : Prop where
  old : Table.Valid N.score w.old
  high : w.high.Pairwise (· < ·)
  newOld : Table.Valid M.score v.old
  newHigh : v.high.Pairwise (· < ·)
  sizes : w.old.length = v.old.length
  counts : w.high.length = v.high.length

theorem Matched.replace (p : C.Correct N) (q : D.Correct M) (r : Replacement N M w v)
    (k : Matched C N w s u) : ∃ t, Matched D M v t u ∧ height t = height s := by
  obtain ⟨e,n⟩ := k
  induction e with
  | @tail x a g =>
    obtain ⟨z,f⟩ := n _ (List.mem_singleton_self _)
    subst x
    obtain ⟨ok,h,_⟩ := Table.compressed r.old (p.read z).1 g
    obtain ⟨b,j⟩ := (Table.expand_iff (w:=v.old) (t:=a)).mpr fun i m => r.sizes ▸ h i m
    have reg := (Across.change j).lawful r.newOld.back ok
    obtain ⟨y,d,_⟩ := q.write b reg
    have l : (D.read (M.raw y)).term = b.term := by rw [← d,q.fixed_write reg]
    obtain ⟨c,e,hc⟩ := (Table.roundtrip r.newOld.order (D.read (M.raw y)) a).mpr ⟨b,j,l.symm⟩
    refine ⟨.tail (M.raw y),⟨?_,?_⟩,rfl⟩
    · rw [← hc]; exact .tail e
    intro x m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨_,rfl⟩
  | @node h i a b c d k _ _ l r' =>
    change Codec.Native N (values a ++ values b) at n
    obtain ⟨x,⟨u,m⟩,f⟩ := l (fun z j => n z (List.mem_append_left _ j))
    obtain ⟨y,⟨t,o⟩,g⟩ := r' (fun z j => n z (List.mem_append_right _ j))
    have lt : i < v.high.length := r.counts ▸ (List.getElem?_eq_some_iff.mp ((Table.lookup r.high).mp k)).choose
    refine ⟨.node v.high[i] x y,⟨.node ((Table.lookup r.newHigh).mpr (List.getElem?_eq_getElem lt)) u t,?_⟩,?_⟩
    · intro z j
      exact (List.mem_append.mp j).elim (m z) (o z)
    change max (height x) (height y) + 1 = max (height a) (height b) + 1
    rw [f,g]

theorem Matched.height (k : Matched C N w s u) (l : Matched D M v t u) :
    Named.height s = Named.height t := by
  induction s generalizing u t with
  | tail =>
    cases t with
    | tail => rfl
    | node => obtain ⟨_,_,_,rfl,_⟩ := l.split; cases k.1
  | node h a b left right =>
    obtain ⟨_,_,_,rfl,_,m,n⟩ := k.split
    cases t with
    | tail => cases l.1
    | node j c d =>
      obtain ⟨_,_,_,e,_,x,y⟩ := l.split
      cases e
      change max (Named.height a) (Named.height b) + 1 = max (Named.height c) (Named.height d) + 1
      rw [left m x,right n y]

end R5Z.Cantor.Named
