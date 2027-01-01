import R5ZFrontBoundReprice

/-! 局部传送不要求初段对换名封闭。只对指定域内的实头使用自然性。 -/
namespace R5ZFrontAcross
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open Named (Books heads SmallTails)
open R5ZFrontBound (J)
set_option maxHeartbeats 2200000
variable {α β : Type} [LinearOrder α] [LinearOrder β]

abbrev Slice (A : LiftRun α) (F : Face α) (h : Option α) (n : ℕ) (x : α) :=
  J F h x ∧ A.Level F n x

structure Local (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (N : Names α) (M : Names β) (S : α → Prop) (T : β → Prop)
    (P : α → Prop) (Q : β → Prop) (f : α → Option β) : Prop where
  left : Side A F N S
  right : Side D G M T
  empty : A.site.Empty D.site
  target : ∀ y, Q y → G.Fin y
  seg : Segment F G P Q f
  nat : NaturalOn F N G M P f

variable {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
variable {N : Names α} {M : Names β} {S P : α → Prop} {T Q : β → Prop}
variable {b : Books α α} {w : List α} {c : Books β β} {v : List β}
variable {f : α → Option β} {g : β → Option α} {x : α} {y : β}

theorem Local.checks (a : Local A D F G N M S T P Q f) (p : Piece A F N S P b w) :
    A.Checks D G.real f b w := by
  refine ⟨?_,fun x u z h => a.seg.lt x (p.prior _ u) z (p.prior _ h)⟩
  intro x u y e
  obtain ⟨j,o⟩ := a.seg.result (p.prior _ u) e
  refine ⟨(a.target _ j).1,?_⟩
  rw [Linked,a.left.query,a.right.query,a.left.codec,a.right.codec]
  exact o

theorem Local.rows (a : Local A D F G N M S T P Q f) (p : Piece A F N S P b w) :
    Rows A D N M T f w :=
  LiftRun.rows a.left.src a.right.src a.left.sup a.right.graft a.empty p.cover (a.checks p)

theorem Local.cover (a : Local A D F G N M S T P Q f) (p : Piece A F N S P b w)
    (e : A.transfer D f b w = some (c,v)) : D.Cover M T G.real c v :=
  (a.rows p).cover a.left.src a.right.src a.left.sup a.right.sup p.cover
    (a.left.codec.symm ▸ p.low) (a.checks p) e

theorem Local.back (a : Local A D F G N M S T P Q f) (p : Piece A F N S P b w)
    (e : A.transfer D f b w = some (c,v)) (o : Returns P f g) :
    D.transfer A g c v = some (b,w) :=
  (a.rows p).back a.left.src a.right.src a.left.sup p.cover
    (a.left.codec.symm ▸ p.low) e (fun _ j => o _ (p.prior _ j))

theorem Local.tracks (a : Local A D F G N M S T P Q f) (p : Piece A F N S P b w)
    (e : A.transfer D f b w = some (c,v)) (l : F.Fin x) (r : G.real y)
    (s : Uses F x b) (t : Uses G y c) : G.Fin y ∧ Tracks F G x y := by
  obtain ⟨u,h,_⟩ := transfer_iff.mp e
  rw [a.left.codec,a.right.codec] at u
  exact s.tracks a.left.model a.right.model l r t u h
    (fun _ i _ g => (a.seg.result (p.prior _ (.inl i)) g).2)

theorem Local.move (a : Local A D F G N M S T P Q f) (t : A.Prepares D F.Fin)
    (l : F.Fin x) (u : A.raise x = some (b,w)) (p : Piece A F N S P b w) :
    ∃ c v, A.transfer D f b w = some (c,v) ∧ D.Cover M T G.real c v := by
  obtain ⟨⟨c,v⟩,e⟩ := (t _ l _ _ u f).mpr (fun _ i => by
    obtain ⟨y,k,_⟩ := a.seg.out _ (p.prior _ i)
    exact ⟨_,k⟩)
  exact ⟨c,v,e,a.cover p e⟩

namespace Local
variable (a : Local A D F G N M S T P Q f) {z : α} {r : β}
include a

theorem target_heads (s : S x) (p : ∀ i ∈ heads (A.site.tree x), P i)
    (row : Row A D N M f x y) : ∀ j ∈ heads (D.site.tree y), Q j := by
  intro j m
  obtain ⟨i,l,e⟩ := (StableTransfer.row_heads a.left.src a.right.src s row j).mp m
  exact (a.seg.result (p i l) e).1

theorem target_calls (p : Piece A F N S P b w) (e : A.transfer D f b w = some (c,v)) :
    ∀ j, D.Calls c v j → Q j := by
  obtain ⟨_,u,t⟩ := transfer_iff.mp e
  rintro j (m|⟨y,l,k⟩)
  · obtain ⟨x,n,h⟩ := Table.memberRight (Table.map_iff.mp u) m
    exact (a.seg.result (p.prior _ (.inl n)) h).1
  obtain ⟨x,n,h⟩ := Table.memberRight (Table.map_iff.mp t) l
  exact a.target_heads (p.cover.supply _ n) (fun _ i => p.prior _ (.inr ⟨_,n,i⟩))
    (a.rows p _ n _ h).2 j k

/-- 重标后的目标头由源侧已经在域中的头确定。 -/
theorem renamed {k : α → Option α} {l : β → Option β} (p : P x) (q : P z)
    (i : On N N k (A.site.q.support x)) (j : On M M l (D.site.q.support y))
    (comm : ∀ u ∈ A.site.q.support x,
      (k u).bind (A.site.c.moveSmall D.site.c) = (A.site.c.moveSmall D.site.c u).bind l)
    (e : F.rename k x = some z) (t : f x = some y) (o : G.rename l y = some r) :
    f z = some r ∧ Q r := by
  rw [a.left.query] at i
  rw [a.right.query] at j
  rw [a.left.query,a.left.codec,a.right.codec] at comm
  have g := (a.nat.rename _ p _ t _ _ i j comm _ e q).trans o
  exact ⟨g,(a.seg.result q g).1⟩

theorem supplied (s : S x) (p : ∀ i ∈ heads (A.site.tree x), P i)
    (l : SmallTails N [A.site.tree x]) (e : A.finite D f x = some y) : T y ∧ Row A D N M f x y := by
  refine graft a.left.src a.right.src a.right.graft a.empty s l
    (fun _ i _ j => a.seg.lt _ (p _ i) _ (p _ j)) ?_ e
  exact fun _ m _ g => (a.target _ (a.seg.result (p _ m) g).1).1

theorem finite_lt (p : S x ∧ (∀ i ∈ heads (A.site.tree x), P i) ∧ SmallTails N [A.site.tree x])
    (q : S z ∧ (∀ i ∈ heads (A.site.tree z), P i) ∧ SmallTails N [A.site.tree z])
    (m : x < z) (e : A.finite D f x = some y) (d : A.finite D f z = some r) : y < r := by
  obtain ⟨s,i⟩ := a.supplied p.1 p.2.1 p.2.2 e
  obtain ⟨t,j⟩ := a.supplied q.1 q.2.1 q.2.2 d
  have u : ∀ i ∈ heads (A.site.tree x) ++ heads (A.site.tree z), P i :=
    List.forall_mem_append.mpr ⟨p.2.1,q.2.1⟩
  exact i.lt a.left.src a.right.src p.1 q.1 s t p.2.2 q.2.2 j
    (fun _ l _ n => a.seg.lt _ (u _ l) _ (u _ n)) m
end Local
end R5ZFrontAcross
