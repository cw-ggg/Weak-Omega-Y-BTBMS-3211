import R5ZFrontLevel

/-! 只使用本次源册的调用。目标调用沿高头表或字母树回溯到源调用。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZFrontLevel
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZFrontBound (J Cut PriorCalls Root Fresh)
open Named (Books)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
  {N : Names α} {M : Names β} {S U : α → Prop} {T V : β → Prop}
  {h : Option α} {k : Option β} {f : α → Option β} {g : β → Option α}
  {n : ℕ} {x : α} {y : β} {b : Books α α} {w : List α} {c : Books β β} {v : List β}

theorem piece (a : Rules A F N S) (i : Slice A F h (n+1) x) (e : A.raise x = some (b,w))
    (p : PriorCalls A F h (A.Level F n) b w) : Piece A F N S (Slice A F h n) b w :=
  ⟨(a.piece i.2 e).cover,(a.piece i.2 e).low,p.raw⟩

variable (a : Bridge A D F G N M S T) (l : Both A D F G h k n f g)
include a l

theorem checks (p : Piece A F N S (Slice A F h n) b w) : A.Checks D G.real f b w := by
  refine ⟨?_,fun x i z j => l.1.seg.lt x (p.prior _ i) z (p.prior _ j)⟩
  intro z i t e
  obtain ⟨j,o⟩ := l.1.seg.result (p.prior _ i) e
  refine ⟨j.1.1.1,?_⟩
  rw [Linked,a.left.query,a.right.query,a.left.codec,a.right.codec]
  exact o

theorem move (i : F.Fin x) (u : A.raise x = some (b,w))
    (p : Piece A F N S (Slice A F h n) b w) :
    ∃ c v, A.transfer D f b w = some (c,v) ∧ Piece D G M T (Slice D G k n) c v ∧
      D.transfer A g c v = some (b,w) := by
  obtain ⟨⟨c,v⟩,e⟩ := (a.inputs _ i _ _ u f).mpr (fun _ j => by
    obtain ⟨_,m,_⟩ := l.1.seg.out _ (p.prior _ j)
    exact ⟨_,m⟩)
  have q := checks a l p
  have r := rows a.left.src a.right.src a.left.sup a.right.graft a.empty p.cover q
  have low : Tagged A.site.c b.old := a.left.codec.symm ▸ p.low
  have cov := r.cover a.left.src a.right.src a.left.sup a.right.sup p.cover low q e
  refine ⟨_,_,e,⟨cov,?_,?_⟩,r.back a.left.src a.right.src a.left.sup p.cover low e
    (fun _ j => l.1.ret _ (p.prior _ j))⟩
  · have o := (transfer_iff.mp e).1
    rw [a.left.codec,a.right.codec] at o
    exact (R5ZTipTails.move_indices a.left.model.ready.toCorrect a.right.model.ready.toCorrect p.low o).1
  rintro j (m|⟨t,m,z⟩)
  · obtain ⟨_,o,s⟩ := Table.memberRight (Table.map_iff.mp (transfer_iff.mp e).2.1) m
    exact (l.1.seg.result (p.prior _ (.inl o)) s).1
  obtain ⟨d,o,s⟩ := Table.memberRight (Table.map_iff.mp (transfer_iff.mp e).2.2) m
  obtain ⟨_,j',q'⟩ := (StableTransfer.row_heads a.left.src a.right.src (p.cover.supply d o)
    (r d o t s).2 j).mp z
  exact (l.1.seg.result (p.prior _ (.inr ⟨_,o,j'⟩)) q').1

theorem tracks (i : F.Fin x) (u : A.raise x = some (b,w))
    (p : Piece A F N S (Slice A F h n) b w) (e : A.transfer D f b w = some (c,v))
    (j : G.real y) (o : D.raise y = some (c,v)) : G.Fin y ∧ Tracks F G x y := by
  obtain ⟨r,s,_⟩ := transfer_iff.mp e
  rw [a.left.codec,a.right.codec] at r
  exact Uses.tracks a.left.model a.right.model i j (a.left.uses _ i.1 _ _ u)
    (a.right.uses _ j _ _ o) r s (fun _ m _ t => (l.1.seg.result (p.prior _ (.inl m)) t).2)

/-- 若像为稳定头，则它已在对侧前层。逆向交换方块和降层唯一性会把源头放回前层。 -/
theorem fresh_image (i : F.Fin x) (new : ¬ A.Level F n x) (u : A.raise x = some (b,w))
    (j : J G k y) (o : D.raise y = some (c,v)) (back : D.transfer A g c v = some (b,w)) :
    ¬ D.Level G n y := by
  intro old
  have t : Slice D G k n y := ⟨j,old⟩
  obtain ⟨z,r,q,_⟩ := l.2.seg.out _ t
  obtain ⟨_,_,s,m⟩ := l.2.sq _ t _ r _ _ o
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (s.symm.trans back))
  have eq := Option.some.inj ((a.left.lower _ q.2.fin.1 _ _ m).symm.trans (a.left.lower _ i.1 _ _ u))
  exact new (eq ▸ q.2)
end R5ZFrontLevel
