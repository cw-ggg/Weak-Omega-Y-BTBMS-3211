import R5ZTipDescentOrder

namespace R5ZTipDescent
open R5Z.Cantor R5Z.Cantor.Queries R5ZHeadWF
open R5Z.Cantor.Queries.LiftRun
open R5ZLiftAcrossOrder (ordered)
open Named (Books)
set_option maxHeartbeats 1800000
variable {X : Type} [LinearOrder X] {F : Face X} {N : Names X} {x y : X} {l : List X}
variable (a : F.Model N) (wf : WellFounded ((· < ·) : {x // F.Fin x} → {x // F.Fin x} → Prop))
include a wf

/-- 共同旧表中可以有头自身没有使用的项。 -/
theorem numbered (o : Table.Valid N.score l) (t : Tagged F.c l)
    (r : F.real x) (m : F.q.support x ⊆ l) (e : F.rename (F.c.low l) x = some y) :
    F.Fin y ∧ y ≤ x := by
  obtain ⟨u,p,v,b,w⟩ := a.law.numbered a.ready.toCorrect r o m
  have eq := Option.some.inj (p.symm.trans e)
  subst u
  have low : On N N (F.c.low l) (F.q.support x) := (Reletter.indexed a.ready.toCorrect o).sub m
  have high : On N N (F.c.high l) (F.q.support y) := low.after w
    (.identical (a.law.valid _ r).fixed) (fun _ j => Reletter.restore a.ready.toCorrect (m j))
  obtain ⟨z,g,_⟩ := a.law.run _ v _ high
  have j := a.law.compose _ r _ low _ e _ high _ g some
    (fun _ h => Reletter.restore a.ready.toCorrect (m h))
  have eq := Option.some.inj (j.symm.trans (a.law.identity _ r some (fun _ _ => rfl)))
  subst z
  let k := fun i : ℕ => l[i]?.bind F.c.index
  have entry (i : ℕ) (h : i < l.length) : ∃ d, l[i]? = some (F.c.tag d) ∧ k i = some d := by
    obtain ⟨d,u⟩ := t _ (List.getElem_mem h)
    have p := (List.getElem?_eq_getElem h).trans (congrArg some u)
    exact ⟨d,p,by unfold k; rw [p,Option.bind_some,a.ready.index]⟩
  refine ⟨⟨v,b⟩,stretch a wf (n:=l.length) (k:=k) ?_ ?_ ?_ v ?_ g⟩
  · intro i h
    obtain ⟨d,_,p⟩ := entry i h
    exact ⟨d,p⟩
  · intro i j d u lt e₁ e₂
    obtain ⟨_,g₁,_⟩ := Option.bind_eq_some_iff.mp e₁
    obtain ⟨_,g₂,_⟩ := Option.bind_eq_some_iff.mp e₂
    obtain ⟨_,p,q⟩ := entry i (List.getElem?_eq_some_iff.mp g₁).choose
    obtain ⟨_,s,t'⟩ := entry j (List.getElem?_eq_some_iff.mp g₂).choose
    rw [Option.some.inj (e₁.symm.trans q),Option.some.inj (e₂.symm.trans t')]
    exact a.ready.tag_order.lt_iff_lt.mp ((Table.lookup_lt o.order p s).mp lt)
  · intro i h
    obtain ⟨_,p,q⟩ := entry i h
    rw [Codec.high,a.ready.index,Option.bind_some,p,q,Option.map_some]
  intro z h
  obtain ⟨u,i,q⟩ := Table.memberRight (Table.map_iff.mp w) h
  exact ⟨_,List.idxOf_lt_length_of_mem (m i),Option.some.inj
    (q.symm.trans (Reletter.indexed_tag F.c (m i)))⟩

theorem dense (v : F.Fin x) : ∃ u, F.dense x = some u ∧ F.Fin u ∧ u ≤ x := by
  obtain ⟨u,e,_⟩ := R5ZHeadNatural.lower a v
  exact ⟨u,e,numbered a wf (a.law.valid _ v.1) v.2 v.1 (List.Subset.refl _) e⟩

omit a wf in
abbrev plain (F : Face X) (x : X) : Books X X := ⟨[],F.q.support x⟩

/-- 右头先单独压紧，再按联合册重标，等于直接按联合旧表压名。 -/
theorem right {b : Books X X} {d : X} (v : F.Fin x) (t : Tagged F.c b.old)
    (p : F.dense x = some d)
    (e : F.rename (reprice F (plain F x) (unionBook b (plain F x))) d = some y) :
    F.Fin y ∧ y ≤ x := by
  let u := unionBook b (plain F x)
  let k := reprice F (plain F x) u
  have members (z : X) : z ∈ u.old ↔ z ∈ b.old ∨ z ∈ F.q.support x := by
    simp [u,unionBook]
  have sub : F.q.support x ⊆ u.old := fun _ i => (members _).mpr (.inr i)
  have tags : Tagged F.c u.old := fun _ m => ((members _).mp m).elim (t _) (v.2 _)
  have valid : Table.Valid N.score u.old := by
    have fixed : ∀ z ∈ u.old, Fixed N z := by
      intro z j
      obtain ⟨_,rfl⟩ := tags _ j
      rw [Fixed,a.ready.tag,Small.epsilon]
    exact ⟨ordered _,fixed,fun z i w j => by simpa using a.ready.lt z w (fixed _ i) (fixed _ j)⟩
  have agree : ∀ z ∈ F.q.support x, (F.c.low (F.q.support x) z).bind k = F.c.low u.old z := by
    intro z j
    have l := List.idxOf_lt_length_of_mem j
    unfold Codec.low k reprice slot
    simp only [Table.number,if_pos j,Option.map_some,Option.bind_some,a.ready.index,
      if_pos l,List.getElem?_idxOf j]
  have low : On N N (F.c.low (F.q.support x)) (F.q.support x) :=
    Reletter.indexed a.ready.toCorrect (a.law.valid _ v.1)
  have step := (a.law.forward v.1 low p).2
  have high : On N N k (F.q.support d) := low.after step
    ((Reletter.indexed a.ready.toCorrect valid).sub sub) agree
  exact numbered a wf valid tags v.1 sub (a.law.compose _ v.1 _ low _ p _ high _ e _ agree)
end R5ZTipDescent
