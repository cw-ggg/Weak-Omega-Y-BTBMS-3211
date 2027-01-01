import R5ZCantorLiftLevels
/-! Moving a piece uses the recursive theorem only on its calls. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Cantor.Queries.LiftRun
open Named (Books heads)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
variable {N : Names α} {M : Names β} {S P : α → Prop} {T Q : β → Prop}
variable {b : Books α α} {w : List α} {c : Books β β} {v : List β}
variable {f : α → Option β} {g : β → Option α} {x : α} {y : β}

theorem Segment.result (s : Segment F G P Q f) (u : P x) (e : f x = some y) :
    Q y ∧ Tracks F G x y := by
  obtain ⟨z,r,j,t⟩ := s.out _ u
  obtain rfl := Option.some.inj (r.symm.trans e)
  exact ⟨j,t⟩

theorem Align.checks (a : Align A D F G N M S T P Q f) (p : Piece A F N S P b w) :
    A.Checks D G.real f b w := by
  refine ⟨?_,fun x u z h => a.seg.lt x (p.prior _ u) z (p.prior _ h)⟩
  intro x u y e
  obtain ⟨j,o⟩ := a.seg.result (p.prior _ u) e
  refine ⟨(a.target _ j).1,?_⟩
  rw [Linked,a.left.query,a.right.query,a.left.codec,a.right.codec]
  exact o

theorem Align.rows (a : Align A D F G N M S T P Q f) (p : Piece A F N S P b w) :
    Rows A D N M T f w :=
  LiftRun.rows a.left.src a.right.src a.left.sup a.right.graft a.empty p.cover (a.checks p)

theorem Align.cover (a : Align A D F G N M S T P Q f) (p : Piece A F N S P b w)
    (e : A.transfer D f b w = some (c,v)) : D.Cover M T G.real c v :=
  (a.rows p).cover a.left.src a.right.src a.left.sup a.right.sup p.cover
    (a.left.codec.symm ▸ p.low) (a.checks p) e

theorem Align.back (a : Align A D F G N M S T P Q f) (p : Piece A F N S P b w)
    (e : A.transfer D f b w = some (c,v)) (o : Returns P f g) :
    D.transfer A g c v = some (b,w) :=
  (a.rows p).back a.left.src a.right.src a.left.sup p.cover
    (a.left.codec.symm ▸ p.low) e (fun _ j => o _ (p.prior _ j))

theorem Align.tracks (a : Align A D F G N M S T P Q f) (p : Piece A F N S P b w)
    (e : A.transfer D f b w = some (c,v)) (l : F.Fin x) (r : G.real y)
    (s : Uses F x b) (t : Uses G y c) : G.Fin y ∧ Tracks F G x y := by
  obtain ⟨u,h,_⟩ := transfer_iff.mp e
  rw [a.left.codec,a.right.codec] at u
  exact s.tracks a.left.model a.right.model l r t u h
    (fun _ i _ g => (a.seg.result (p.prior _ (.inl i)) g).2)

theorem Align.move (a : Align A D F G N M S T P Q f) (t : A.Prepares D F.Fin)
    (l : F.Fin x) (u : A.raise x = some (b,w)) (p : Piece A F N S P b w) :
    ∃ c v, A.transfer D f b w = some (c,v) ∧ D.Cover M T G.real c v := by
  obtain ⟨⟨c,v⟩,e⟩ := (t _ l _ _ u f).mpr (fun _ i => by
    obtain ⟨y,k,_⟩ := a.seg.out _ (p.prior _ i)
    exact ⟨_,k⟩)
  exact ⟨c,v,e,a.cover p e⟩
end R5Z.Cantor.Queries.LiftRun
