import R5ZFullPairRankBT
/-! 外层仅读两条实头的返回值。两侧各自的固定点资格足以保证原字复原。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5ZFullPairRank
open R5Z.Cantor R5Z.Cantor.Queries
open R5ZHeadWF (yFace bFace)
open Heads (Forward Backward fromY fromBT)
open LiftRun (toB toY)
open R5ZStableSeeds (send back)
open Weak (Word)

structure Single (x d : Word) : Prop where
  fixed : Fixed Y x
  blocks : weak.blocks x = [d]
  fin : yFace.Fin d
  stable : R5ZStableY.stable d = true
  support : weak.support d = []

variable {x d : Word} {k : ℕ} {p : Bool} {r : Forward} {s : Backward}

theorem Single.tree (a : Single x d) : R5ZTreeY.tree d = .node d (.tail []) (.tail []) := by
  have j := R5ZTreeY.joined a.fin.1.2 (ds:=[]) (by simp [R5Z.Letter.Pieces]) R5ZTreeY.zero
  rw [show R5ZTreeY.raw [] [] = [] from rfl,List.append_nil] at j
  rw [R5ZTreeY.tree_eq a.fin.1.1,j.2.1,j.2.2];rfl

theorem Single.entry (a : Single x d) (k : ℕ) (p : Bool) (r : Forward) (s : Backward) :
    weak.calls x = [] ∧ ordinary.calls (target k p) = [] ∧
    yFace.dense d = some d ∧ bFace.dense (headB k p) = some (headB k p) ∧
    toB r d = (r d).filter R5ZStableBT.stable ∧
    toY s (headB k p) = (s (headB k p)).filter R5ZStableY.stable := by
  refine ⟨?_,?_,?_,?_,LiftRun.terminalY r a.stable,LiftRun.terminalB s (stableB k p)⟩
  · rw [calls,a.blocks,List.flatMap_singleton,a.support]
  · rw [calls,blocksB,List.flatMap_singleton,supportB]
  · apply Heads.weak_model.law.identity _ a.fin.1
    change ∀ t ∈ weak.support d, _
    rw [a.support];simp
  apply Heads.ordinary_model.law.identity _ (realB k p)
  change ∀ t ∈ ordinary.support (headB k p), _
  rw [supportB];simp

theorem Single.letterY (a : Single x d) (e : r d = some (headB k p)) :
    Heads.letterY (toB r) d [] = some (headB k p) := by
  have z : toB r d = some (headB k p) := by
    rw [LiftRun.terminalY _ a.stable,e,Option.filter_some,stableB];rfl
  unfold Heads.letterY Site.transportY
  apply R5ZStableSeeds.singleton Site.weak_source Site.ordinary_source Site.weak_empty
    (R5ZYFirst.native_iff.mpr a.fin.1.1) (supplied k p) a.tree (treeB k p)
  exact LiftRun.empty_head Heads.weak_model Heads.ordinary_model a.fin.1 (realB k p)
    a.support (supportB k p) z

theorem Single.returnLetter (a : Single x d) {w : BTBMS.Forest}
    (h : R5ZSupportBT.Supplied w) (t : R5ZTreeBT.tree w = .node w (.tail .empty) (.tail .empty))
    (u : R5ZZoneBTRun.RealHead w) (v : ordinary.support w = [])
    (z : toY s w = some d) : Heads.letterB (toY s) w [] = some d := by
  unfold Heads.letterB Site.transportB
  apply R5ZStableSeeds.singleton Site.ordinary_source Site.weak_source Site.ordinary_empty
    h (R5ZYFirst.native_iff.mpr a.fin.1.1) t a.tree
  exact LiftRun.empty_head Heads.ordinary_model Heads.weak_model u a.fin.1 v a.support z

theorem Single.letterB (a : Single x d) (f : s (headB k p) = some d) :
    Heads.letterB (toY s) (headB k p) [] = some d := by
  have z : toY s (headB k p) = some d := by
    rw [LiftRun.terminalB _ (stableB k p),f,Option.filter_some,a.stable];rfl
  exact a.returnLetter (supplied k p) (treeB k p) (realB k p) (supportB k p) z

theorem Single.send (a : Single x d) (e : r d = some (headB k p)) :
    send r x = some (target k p) :=
  minimum weak_step forests a.fixed (fixedB k p) 1 a.blocks (blocksB k p) a.support (a.letterY e)

theorem Single.back (a : Single x d) (f : s (headB k p) = some d) :
    back s (target k p) = some x :=
  minimum ordinary_step words (fixedB k p) a.fixed 1 (blocksB k p) a.blocks (supportB k p) (a.letterB f)

theorem Single.literal (a : Single x d) (k : ℕ) (p : Bool) :
    R5Z.YRestore.restoreY [d] = x ∧ R5ZSupportBT.joinLetters [headB k p] = target k p := by
  exact ⟨a.blocks ▸ words.back x a.fixed,blocksB k p ▸ forests.back _ (fixedB k p)⟩

theorem atom {α : Type} {N : Names α} {C : Codec α} (c : C.Correct N)
    {z : α} (h : Fixed N z) : (C.read z).term = .atom z := by
  obtain ⟨u,rfl,_⟩ := N.fixed h
  exact Normal.unique N.identify (c.read u).1 (.leaf h) ((c.read u).2.trans (N.read u).symm)

end R5ZFullPairRank
