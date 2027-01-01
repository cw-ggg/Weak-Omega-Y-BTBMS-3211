import R5ZCantorLiftFrontierCalls
/-! The support calculation can precede the outer check. No validity of the
    target is used. Both support directories are sorted even on provisional heads. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipStruct (Tree Scope Law fresh read_forest)
open R5ZTipTails (Represents move_iff)
open R5ZTipDepth (Machine limit)
open R5ZHeadWF (yFace bFace)
open Weak (Word)
open BTBMS (Forest)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
  {N : Names α} {M : Names β} {P : Machine α β}
  {a : R5ZTipStruct.Codec α} {b : R5ZTipStruct.Codec β}
  {x : α} {y : β} {l : Trees α} {r : Trees β}

def LeavesAgree (a : R5ZTipStruct.Codec α) (b : R5ZTipStruct.Codec β)
    (l : Trees α) (r : Trees β) :=
  ∀ i, i ∈ l.flatMap (Tree.support a.leaves) ↔ i ∈ r.flatMap (Tree.support b.leaves)

theorem support (f : F.c.Ready N) (g : G.c.Ready M)
    (s : (F.q.support x).Pairwise (· < ·)) (t : (G.q.support y).Pairwise (· < ·))
    (src : Represents F a x l) (dst : Represents G b y r) (h : LeavesAgree a b l r) :
    Tracks F G x y ∧ Tracks G F y x := by
  have u : Tagged F.c (F.q.support x) := by
    intro z i
    obtain ⟨j,_,e⟩ := (src z).mp i
    exact ⟨j,e⟩
  have v : Tagged G.c (G.q.support y) := by
    intro z i
    obtain ⟨j,_,e⟩ := (dst z).mp i
    exact ⟨j,e⟩
  have same : ∀ i, F.c.tag i ∈ F.q.support x ↔ G.c.tag i ∈ G.q.support y := by
    intro i
    rw [src,dst]
    simp only [f.toCorrect.tag_inj.eq_iff,g.toCorrect.tag_inj.eq_iff,exists_eq_right']
    exact h i
  exact ⟨(move_iff f g u v s t).mpr same,(move_iff g f v u t s).mpr fun i => (same i).symm⟩

theorem supportY {x : Word} {y : Forest} {l : Trees Word} {r : Trees Forest}
    {a : R5ZTipStruct.Codec Word} {b : R5ZTipStruct.Codec Forest}
    (src : Represents yFace a x l) (dst : Represents bFace b y r) (h : LeavesAgree a b l r) :
    Tracks yFace bFace x y ∧ Tracks bFace yFace y x :=
  support Codec.word_ready Codec.forest_ready (Table.sorted _) (Table.sorted _) src dst h

omit [LinearOrder α] [LinearOrder β] in
theorem Trace.support [SizeOf α] {p : Scope α} {q : Scope β} {g : R5ZTipStruct.Pass β α}
    (t : Trace A D P x y l r)
    (law : Law P.src P.dst (callback A D P) g p q (fresh (P.src.headLeaves x)))
    (ok : ∀ i ∈ l, p.tree i) : LeavesAgree P.src P.dst l r := by
  obtain ⟨log,e⟩ := t.move
  exact (read_forest law ok e (le_max_left _ (sizeOf l + 1))
    (Nat.lt_of_succ_le (le_max_right _ _))).2.2
end R5Z.Cantor.Queries.LiftRun.Frontier
