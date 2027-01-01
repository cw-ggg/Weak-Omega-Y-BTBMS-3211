import R5ZCantorTreeDomain
/-! Joint replacement needs strict comparison only among names actually queried. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Cantor.Named
open Ordinal hiding zero
open scoped Ordinal
variable {H J α β : Type} [LinearOrder H] [LinearOrder J] [LinearOrder α] [LinearOrder β]
variable {C : Codec α} {D : Codec β} {N : Names α} {M : Names β}
variable {w : Books H α} {v : Books J β} {ts : List (Named H α)}
variable {rs : List (Named J β)} {n : ℕ} {f : H → Option J} {g : α → Option β}

def Rising (f : H → Option J) (xs : List H) :=
  ∀ a ∈ xs, ∀ b ∈ xs, a < b → ∀ i j, f a = some i → f b = some j → i < j

theorem Rising.target {xs : List H} {ys : List J} (r : Rising f xs)
    (b : xs.Pairwise (· < ·)) (k : Table.Parallel f xs ys) : ys.Pairwise (· < ·) := by
  obtain ⟨d,l⟩ := List.forall₂_iff_get.mp k
  apply List.pairwise_iff_getElem.mpr
  intro i j h m e
  have u : i < xs.length := by omega
  have t : j < xs.length := by omega
  exact r _ (List.getElem_mem u) _ (List.getElem_mem t) (List.pairwise_iff_getElem.mp b i j u t e)
    _ _ (l i u h) (l j t m)

structure Respect (M : Names β) (f : H → Option J) (g : α → Option β) (w : Books H α) : Prop where
  high : Rising f w.high
  old : Rising g w.old
  fixed : ∀ x ∈ w.old, ∀ y, g x = some y → ω ^ M.score y = M.score y

theorem respect_of_keeps (q : D.Ready M) (h : Table.Valid N.score w.old)
    (k : Codec.Keeps N M g) (s : Rising f w.high) : Respect M f g w := by
  have l : ∀ x ∈ w.old, ∀ y, g x = some y → ω ^ M.score y = M.score y := by
    intro x m y e
    rw [← k x y e];exact h.fixed x m
  refine ⟨s,?_,l⟩
  intro a m b n e i j x y
  apply of_decide_eq_true
  apply (q.lt _ _ (l a m i x) (l b n j y)).mpr
  rw [← k a i x,← k b j y]
  exact (h.rank _ m _ n).mp e

theorem Respect.replacement (q : D.Ready M) (h : Table.Valid N.score w.old)
    (s : w.high.Pairwise (· < ·)) (z : Respect M f g w) (e : w.translate f g = some v) :
    Replacement N M w v := by
  obtain ⟨l,k⟩ := Books.translated.mp e
  have a := Table.map_iff.mp l
  have b := Table.map_iff.mp k
  have y : ∀ i ∈ v.old, ω ^ M.score i = M.score i := by
    intro i m
    obtain ⟨x,n,u⟩ := Table.memberRight b m
    exact z.fixed _ n _ u
  refine ⟨h,s,⟨z.old.target h.order b,y,?_⟩,z.high.target s a,b.length_eq,a.length_eq⟩
  intro x m t j
  simpa using q.lt x t (y x m) (y t j)

theorem Equivalent.direct (p : C.Correct N) (q : D.Correct M) (k : Equivalent C N D M w v ts rs)
    (e : w.translate f g = some v) (d : ∀ t ∈ ts, height t ≤ n) :
    ts.mapM (mapAt f (C.move D g) n) = some rs := by
  obtain ⟨us,l,r⟩ := k.shared
  have u : Replacement N M w v := ⟨l.valid,l.high_order,r.valid,r.high_order,k.sizes,k.counts⟩
  obtain ⟨a,b⟩ := Books.translated.mp e
  obtain ⟨ll,x⟩ := List.forall₂_iff_get.mp l.all
  obtain ⟨rr,y⟩ := List.forall₂_iff_get.mp r.all
  apply Table.map_iff.mpr
  refine List.forall₂_iff_get.mpr ⟨ll.trans rr.symm,fun i j h => ?_⟩
  have m : i < us.length := by omega
  exact Matched.map p q u (Table.map_iff.mp a) (Table.map_iff.mp b) (x i j m) (y i h m)
    (d _ (List.getElem_mem j))

theorem across_eq (p : C.Ready N) (q : D.Ready M) (a : RawOrder N) (b : RawOrder M)
    (s : Admissible N n ts) (z : Respect M f g (books C n ts)) :
    across C D f g n ts = ts.mapM (mapAt f (C.move D g) n) := by
  have k := covers p s.toInput
  unfold across
  cases e : (books C n ts).translate f g with
  | none =>
    rw [Option.bind_none]
    by_contra r
    obtain ⟨rs,h⟩ := Option.ne_none_iff_exists'.mp (Ne.symm r)
    obtain ⟨_,w⟩ := (domain (D:=D) p s.toInput).mp ⟨rs,h⟩
    rw [e] at w
    contradiction
  | some v =>
    obtain ⟨rs,l,_,_,_,u,_⟩ := switch_to p q a b s (z.replacement q k.valid k.high_order e)
    exact l.trans (u.direct p.toCorrect q.toCorrect e s.depth).symm

end R5Z.Cantor.Named
