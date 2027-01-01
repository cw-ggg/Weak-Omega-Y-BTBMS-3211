import R5ZSiteSweepIndex

/-! 从旧 Plus 端点起，无限次严格推进。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZSiteSweep
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.Site
open LiftRun (yRun bRun toB toY)
open Weak (Word)
open BTBMS (Forest)
open R5ZSiteRun (next_realY next_realB next_stage next_Bstage nextY nextB fifth)
variable {r : Heads.Forward} {s : Heads.Backward} {h : Word} {k : Forest}

theorem low_five : LY [4,5] := by
  have v := R5ZYFirst.native_iff.mpr ((infoY next_realY next_stage.1).2.1 _ (.head _))
  have t := (weak_source.good _ v).native
  rw [List.flatMap_singleton] at t
  obtain ⟨x,i⟩ := t [1] (by exact .head _)
  obtain ⟨y,j,q⟩ := Small.nativeY 0
  exact ⟨x,⟨v,by rw [i];rfl⟩,(Named.words_order x y).mpr (by
    change Y.raw y = _ at j;rw [i,j];decide) |>.trans_eq q⟩

theorem low_fifth : LB fifth := by
  obtain ⟨_,e,_⟩ := infoB next_realB next_Bstage.1
  have v := (R5ZRaisedBT.valid_iff.mp (R5ZRaiseImageBT.data_of_encode e).2.1).2.1 _ (.head _)
  obtain ⟨x,i,_⟩ := R5ZBTAdmit.root_exists
  refine ⟨x,⟨v,?_⟩,(R5ZFan.unit.mp i).trans_lt (OneY.PairPTO.epsilonAbove_lt 1)⟩
  change B.raw x = _ at i;rw [i];rfl

theorem first (r : Heads.Forward) (s : Heads.Backward) : Stage r s nextY nextB :=
  ⟨⟨next_realY,_,next_stage.1,List.forall_mem_singleton.mpr low_five,List.pairwise_singleton _ _⟩,
    ⟨next_realB,_,next_Bstage.1,List.forall_mem_singleton.mpr low_fifth,List.pairwise_singleton _ _⟩,
    R5ZSiteRun.next_toB r,R5ZSiteRun.next_toY s⟩

open R5ZSiteRun.Plus (stopY stopB endY endB frontier)

theorem plus (r : Heads.Forward) (s : Heads.Backward) : Stage r s stopY stopB := by
  obtain ⟨x,y,a,t⟩ := (first r s).next
  have e : x = stopY := le_antisymm
    (le_of_not_gt (fun l => frontier.2.2.1.not_ge ((t.left _ frontier.1).mp l)))
    (le_of_not_gt (fun l => t.strictY.not_ge ((R5ZSiteRun.Plus.headsY a.weak.1).mpr l)))
  have j : y = stopB := le_antisymm
    (le_of_not_gt (fun l => frontier.2.2.2.2.not_ge ((t.right _ frontier.2.1).mp l)))
    (le_of_not_gt (fun l => t.strictB.not_ge ((R5ZSiteRun.Plus.headsB a.ordinary.1).mpr l)))
  rwa [← e,← j]

theorem start : EY stopY = endY ∧ EB stopB = endB := by
  have j := words.back _ R5ZSiteRun.Plus.edge_fixed
  have k := forests.back _ R5ZSiteRun.Plus.fixedB
  rw [R5ZSiteRun.Plus.edge_blocks] at j
  rw [R5ZSiteRun.Plus.blocksB] at k
  exact ⟨j,k⟩

theorem through_plus (r : Heads.Forward) (s : Heads.Backward) :
    Heads.fromY (toB r) endY = some endB ∧ Heads.fromBT (toB r) (toY s) endB = some endY := by
  rw [←start.1,←start.2];exact (plus r s).ready.accept

theorem Stage.infinite (a : Stage r s h k) : ∃ X : ℕ → Word, ∃ Z : ℕ → Forest,
    X 0 = h ∧ Z 0 = k ∧ (∀ n, Stage r s (X n) (Z n)) ∧
    (∀ n, Step (X n) (Z n) (X (n+1)) (Z (n+1))) ∧
    StrictMono X ∧ StrictMono Z ∧ StrictMono (EY ∘ X) ∧ StrictMono (EB ∘ Z) := by
  let I := {p : Word × Forest // Stage r s p.1 p.2}
  have q (i : I) : ∃ j : I, Step i.val.1 i.val.2 j.val.1 j.val.2 := by
    obtain ⟨x,y,w,z⟩ := i.property.next
    exact ⟨⟨(x,y),w⟩,z⟩
  obtain ⟨f,l⟩ := Classical.axiomOfChoice q
  let F : ℕ → I := Nat.rec ⟨(h,k),a⟩ (fun _ i => f i)
  refine ⟨fun n => (F n).val.1,fun n => (F n).val.2,rfl,rfl,fun n => (F n).property,
    fun n => l (F n),strictMono_nat_of_lt_succ (fun n => (l (F n)).strictY),
    strictMono_nat_of_lt_succ (fun n => (l (F n)).strictB),?_,?_⟩
  · exact strictMono_nat_of_lt_succ fun n => ((F n).property.seed.orderY (F (n+1)).property.seed).mpr (l (F n)).strictY
  exact strictMono_nat_of_lt_succ fun n => ((F n).property.seed.orderB (F (n+1)).property.seed).mpr (l (F n)).strictB
end R5ZSiteSweep
