import R5ZCantorSiteBook
/-! Moving a finite alphabet of real heads together with the old names. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Cantor.Queries.Site
open Named (heads values height Admissible books Books Respect Undo)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : Site α} {B : Site β} {N : Names α} {M : Names β}
variable {S H : α → Prop} {T J : β → Prop} {xs : List α} {w : Books α α}
variable {f : α → Option β} {g : BlockMap α β}

namespace Data
variable (a : A.Data N H w xs) (z : BlockLaw A.q N H B.q M J g) (p : On N M f xs)
include a z p

theorem respect (l : B.c.Ready M) : Respect M (A.q.applyBlock g f) f w := by
  have fixed : ∀ x ∈ w.old, ∀ y, f x = some y → Fixed M y := by
    intro x i y e
    obtain ⟨_,j,q⟩ := (p.values _ (a.low i)).2
    rw [Option.some.inj (e.symm.trans j)];exact q
  refine ⟨?_,?_,fixed⟩
  · intro x m y n h
    apply z.lt _ _ (a.supply _ m) (a.supply _ n) h
    apply p.sub
    intro t k
    exact (List.mem_append.mp k).elim (fun e => a.high m e) (fun e => a.high n e)
  intro x m y n h u v e k
  apply of_decide_eq_true
  apply (l.lt u v (fixed _ m _ e) (fixed _ n _ k)).mpr
  exact p.lt _ (a.low m) _ (a.low n) ((a.order.rank _ m _ n).mp h) _ _ e k

theorem total : ∃ v, w.translate (A.q.applyBlock g f) f = some v := by
  obtain ⟨ys,k⟩ := (Table.map_all (f:=f) (xs:=w.old)).mpr (by
    intro x m;obtain ⟨y,l,_⟩ := (p.values _ (a.low m)).2;exact ⟨_,l⟩)
  obtain ⟨hs,l⟩ := (Table.map_all (f:=A.q.applyBlock g f) (xs:=w.high)).mpr (by
    intro x m
    obtain ⟨h,v,_⟩ := z.valid _ (a.supply _ m) _ (p.sub (a.high m))
    exact ⟨_,v⟩)
  exact ⟨⟨hs,ys⟩,Books.translated.mpr ⟨l,k⟩⟩

theorem sent {v : Books β β} (e : w.translate (A.q.applyBlock g f) f = some v) :
    (∀ t ∈ v.high, J t) ∧ ∀ y ∈ B.spread v, ∃ x ∈ xs, f x = some y := by
  obtain ⟨i,l⟩ := Books.translated.mp e
  have b : ∀ t ∈ v.high, J t ∧ ∀ y ∈ B.q.support t, ∃ x ∈ xs, f x = some y := by
    intro t m
    obtain ⟨h,u,r⟩ := Table.memberRight (Table.map_iff.mp i) m
    obtain ⟨s,k,j,p'⟩ := z.valid _ (a.supply _ u) _ (p.sub (a.high u))
    obtain rfl := Option.some.inj (r.symm.trans k)
    refine ⟨j,fun y e => ?_⟩
    obtain ⟨x,o,c⟩ := p' y e
    exact ⟨_,a.high u o,c⟩
  refine ⟨fun _ m => (b _ m).1,?_⟩
  intro y m
  rcases List.mem_append.mp m with t|t
  · obtain ⟨x,k,j⟩ := Table.memberRight (Table.map_iff.mp l) t
    exact ⟨_,a.low k,j⟩
  obtain ⟨t,k,j⟩ := List.mem_flatMap.mp t
  exact (b _ k).2 _ j

omit z [LinearOrder β] in
theorem returned {k : β → Option α} {j : BlockMap β α}
    (r : Retract A.q N H B.q M g j) (h : Undo f k xs) :
    Undo (A.q.applyBlock g f) (B.q.applyBlock j k) w.high ∧ Undo f k w.old := by
  refine ⟨?_,fun _ m => h _ (a.low m)⟩
  intro d m y i
  exact r d (a.supply _ m) f (p.sub (a.high m)) y i k (fun _ t => h _ (a.high m t))
end Data
end R5Z.Cantor.Queries.Site
