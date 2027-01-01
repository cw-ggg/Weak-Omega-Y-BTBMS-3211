import R5ZCantorLiftOrder
import R5ZCantorLiftCover
/-! No used label is lost when heads and tails are transferred separately.
    In particular the new list of letters uses the entire charged directory. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Cantor.Queries.LiftRun
open Named (books Books heads values SmallTails)
variable {α β : Type} {A : LiftRun α} {D : LiftRun β}
variable {N : Names α} {M : Names β} {S H : α → Prop} {T J : β → Prop}
variable {b : Books α α} {w : List α} {x : α} {y : β} {f : α → Option β}

def Linked (A : LiftRun α) (D : LiftRun β) (x : α) (y : β) :=
  (A.site.q.support x).mapM (A.site.c.moveSmall D.site.c) = some (D.site.q.support y)

variable [LinearOrder α] [LinearOrder β]

theorem Cover.tails (a : A.site.Source N S H) (p : A.site.Support S)
    (v : A.Cover N S H b w) (m : x ∈ w) : SmallTails N [A.site.tree x] := by
  have i := v.supply _ m
  have u := (a.good x i).toInput
  apply (Named.indexed_leaves a.ready u).mpr
  rw [(Named.covers a.ready u).old,List.flatMap_singleton]
  intro z j
  obtain ⟨n,_,rfl⟩ := (v.full z).mp (List.mem_flatMap.mpr ⟨_,m,p.low i j⟩)
  exact ⟨_,rfl,a.ready.index n⟩

theorem Cover.members (a : A.site.Source N S H) (p : A.site.Support S) (v : S x) {n : ℕ} (g : Named.Admissible N n [A.site.tree x]) (z : α) :
    z ∈ A.site.q.support x ↔ z ∈ (books A.site.c n [A.site.tree x]).old ∨
    ∃ h ∈ (books A.site.c n [A.site.tree x]).high, z ∈ A.site.q.support h := by
  have k := Named.covers a.ready g.toInput
  simp only [k.high,k.old,List.flatMap_singleton,p _ v]

omit [LinearOrder α] [LinearOrder β] in
theorem mem_image {xs : List α} {ys : List β} (h : xs.mapM f = some ys) (y : β) :
    y ∈ ys ↔ ∃ x ∈ xs, f x = some y := by
  have t := Table.map_iff.mp h
  refine ⟨fun m => Table.memberRight t m,?_⟩
  rintro ⟨x,m,e⟩
  obtain ⟨_,k,j⟩ := Table.memberLeft t m
  exact Option.some.inj (j.symm.trans e) ▸ k

theorem Row.support (a : A.site.Source N S H) (d : D.site.Source M T J)
    (p : A.site.Support S) (q : D.site.Support T) (v : S x) (i : T y)
    (r : Row A D N M f x y) (k : ∀ h ∈ heads (A.site.tree x), ∀ j, f h = some j → Linked A D h j)
    (z : β) : z ∈ D.site.q.support y ↔ ∃ s ∈ A.site.q.support x, A.site.c.moveSmall D.site.c s = some z := by
  obtain ⟨e,o⟩ := Named.Books.translated.mp r.same.paired
  have hx := a.good x v
  have c := Named.covers a.ready hx.toInput
  have u := Cover.members (A:=A) a p v hx
  rw [Cover.members (A:=D) d q i r.same.good,mem_image o]
  constructor
  · rintro (⟨s,m,g⟩|⟨j,m,g⟩)
    · exact ⟨s,(u _).mpr (.inl m),g⟩
    obtain ⟨h,n,t⟩ := Table.memberRight (Table.map_iff.mp e) m
    obtain ⟨s,b,l⟩ := (mem_image (k _ (by simpa using (c.high h).mp n) _ t) _).mp g
    exact ⟨s,(u _).mpr (.inr ⟨_,n,b⟩),l⟩
  rintro ⟨s,m,g⟩
  rcases (u _).mp m with l|⟨h,n,t⟩
  · exact .inl ⟨_,l,g⟩
  obtain ⟨j,o',e'⟩ := Table.memberLeft (Table.map_iff.mp e) n
  exact .inr ⟨_,o',(mem_image (k _ (by simpa using (c.high h).mp n) _ e') _).mpr ⟨_,t,g⟩⟩
end R5Z.Cantor.Queries.LiftRun
