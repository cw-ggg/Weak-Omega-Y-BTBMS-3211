import R5ZCantorSibling
/-! Permission and order on unnumbered packets imply the exact side conditions of the writer. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Cantor.Named
open R5Z.ChargeLabel (Layer Valid budget table)
variable {H α : Type} [LinearOrder H] [LinearOrder α]
variable {C : Codec α} {N : Names α} {w : Books H α}
variable {s : Named H α} {a : Layer} {n : ℕ} {ts : List (Named H α)} {us : List Layer}

theorem BookOrder.ordered (p : BookOrder C N w) (v : Matched C N w s a) :
    Ordered s ↔ Valid w.old.length a := by
  induction s generalizing a with
  | tail x =>
    obtain ⟨z,e⟩ := v.2 _ (List.mem_singleton_self _)
    subst x
    cases v.1 with
    | tail l => exact iff_of_true (.tail _) (Valid.common p.old (p.correct.read z).1 l)
  | node h s t l r =>
    obtain ⟨_,_,_,rfl,e,j,k⟩ := v.split
    constructor
    · intro q
      cases q with
      | node x y i u =>
        have a := (l j).mp x
        have b := (r k).mp y
        have c := (p.cap j e).mpr i
        exact .tree a b c ((p.next j k e a b c).mpr u)
    intro q
    cases q with
    | tree x y i u =>
      exact .node ((l j).mpr x) ((r k).mpr y) ((p.cap j e).mp i) ((p.next j k e x y i).mp u)

theorem Indexed.fit (q : Indexed C N w ts us) (p : C.Correct N) (r : RawOrder N)
    (d : ∀ t ∈ ts, height t ≤ n) (o : ∀ t ∈ ts, Ordered t) :
    Codec.Fits w.old.length (fuel C n ts) us := by
  intro u m
  obtain ⟨t,b,e⟩ := Table.memberRight q.paired m
  have k : Matched C N w t u := ⟨e,fun x l => q.native x (List.mem_flatMap.mpr ⟨_,b,l⟩)⟩
  have v : BookOrder C N w := ⟨p,r,q.valid,q.high_order⟩
  exact ⟨(v.ordered k).mp (o t b),q.budget_bound p d _ m⟩

end R5Z.Cantor.Named
