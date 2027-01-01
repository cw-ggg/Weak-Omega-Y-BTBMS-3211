import R5ZBareClockCuts
import OneYTruth.BareGap.Challenge
/-! 原来的初值、加一护栏与取任意有限子理论都不能给出这种降钟。 -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
namespace R5ZBareClock
open OneY.PairPTO Ordinal
open OmegaY.PTO.Gap hiding dst
open Thin
open R5ZFullPairRank (dst y)
open R5ZHZYScr (screen)
open R5ZYLiftPosition (point)
noncomputable section
attribute [local instance] wo

theorem block_lt (m : ℕ) : (tree m).otp < Y := by
  rw [tree_eq]
  exact (narrow m).trans_le ((Ordinal.le_iSup (fun j => OmegaY.PTO.rho (y false j)) _).trans
    (R5ZFullPairRank.steps false).2.le)

theorem tree_lub : IsLUB (Set.range fun m => (tree m).otp) Y := by
  constructor
  · rintro _ ⟨m,rfl⟩;exact (block_lt m).le
  intro z h
  rw [Y,←exact_clock]
  apply Ordinal.iSup_le
  intro i
  exact (limits i).1.le.trans ((tree_eq i).symm.le.trans (h ⟨i,rfl⟩))

theorem bridge (s : OneY.Numeric.GeneratedExpr) : rho s = OneY.Normalization.rank s.val :=
  OmegaY.Normalization.Bridge.y_pos s

theorem old_lower (n : ℕ) : OneY.Normalization.rank (Native.power 2 n) ≤
    roundRank (by decide : 0 < 2) (n+1) := by
  have h := power_le_round (native_pays 2) (by decide) n
  rw [bridge] at h
  exact h

theorem three : Y ≤ roundRank (by decide : 0 < 2) (2+1) := by
  have e : OneY.Normalization.rank (Native.power 2 2) = Y := R5ZFullPairRank.hzy false
  exact e.ge.trans (old_lower 2)

theorem old_tree {r : ℕ} (l : 3 ≤ r) (m : ℕ) :
    (tree m).otp < (Bare.tree (by decide : 0 < 2) r).otp := by
  exact ((block_lt m).trans_le (three.trans ((roundRank_strict (by decide : 0 < 2)).monotone l))).trans
    (Bare.tree_bounds _ r).1

def ThinTop (z : ℕ × Scores) := ∀ ⦃x y⦄, x < y → y < z.1 → z.2 1 x y ≤ 1

theorem thin_prepare {n m : ℕ} {D E : Scores} {e : ℕ → ℕ} (h : ThinTop (n,D))
    (p : Scores.Prepare 2 n D m E e) : ThinTop (m,E) := by
  induction p with
  | refl => exact h
  | @step w F f c u k j _ cu uw hk l ih =>
    have a : High w F F id := fun _ _ xy y => ⟨ih xy y, fun b => b⟩
    have b : k = 1 → j = 0 := by rintro rfl;exact Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ
      (l.trans (ih cu uw)))
    have t := High.copy a cu uw hk b (Scale.Transition.canonical (j:=j) (fun h _ => h) cu uw)
    exact fun _ _ xy y => (t xy y).1

theorem thin_round {a b : ℕ × Scores} (h : ThinTop b) (p : R 2 a b) : ThinTop a := by
  obtain ⟨m,E,e,q,ml,eq⟩ := p
  intro x y xy yn
  rw [eq]
  exact thin_prepare h q xy (yn.trans ml)

theorem no_guard {m c : ℕ} {D : Scores} (h : ThinTop (c+1+(m+2),D)) :
    ¬ Guard 2 c (m+2) first D := by
  intro g
  have p := g.read (by decide : 1 < 2) (Nat.zero_le 1) (by omega : 1 < m+2)
  have q : D 1 (c+1+0) (c+1+1) ≤ 1 := h (by omega) (by simp)
  change _ = 1 at p
  omega

theorem no_bar {m n x y : ℕ} {D : Scores} (h : ThinTop (m,D)) (xy : x < y) (ym : y < m) :
    ¬ n+2 ≤ D 1 x y := by
  have u : D 1 x y ≤ 1 := h xy ym
  omega

/-- 公平调度中的原始上层 1→2 在每一阶段仍需分数 2。
    故不论在何时、何列，旧的 matchAt 都不能和降钟后的表同用。 -/
theorem no_match {m : ℕ} (hm : 3 ≤ m) (x : Ribbon.Dot 2 m) {z : ℕ × Scores}
    (thin : ThinTop z) : ¬ Ribbon.matchAt x z := by
  rintro ⟨t,w,flag⟩
  obtain ⟨e,d,_⟩ := Ribbon.prepare (r:=2) (m:=m) (Nat.zero_le t)
  have a := d.strict (show 1 < 2 by decide)
  have b := d.slot (show 2 < m by omega)
  have l : 2 ≤ (Ribbon.stage 2 m t).D 1 (e 1) (e 2) := d.ge (i:=1) (show 1 ≤ 2 by decide)
  rw [flag.same _ _ _ a.le b] at l
  have u : z.2 1 (e 1) (e 2) ≤ 1 := thin a (b.trans (by rw [w];exact Nat.lt_succ_self _))
  omega

theorem thin_path {m : ℕ} {z : ℕ × Scores}
    (p : Relation.ReflTransGen (R 2) z (startAt m)) : ThinTop z := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact (ready _).2
  | head h _ ih => exact thin_round ih h

theorem single_proof : Bare.proves (Bare.plus 2) checked ∧ Y ≤ checked.otp ∧
    ∀ m, (tree m).otp < checked.otp := by
  have a : Y ≤ checked.otp := (R5ZHZYMountain.Joint.pair false).trans lower_screen
  exact ⟨proved 0 0,a,fun m => (block_lt m).trans_le a⟩

theorem finite_barrier : ∃ F, Set.Finite F ∧ F ⊆ Bare.plus 2 ∧ Bare.proves F checked ∧
    (∀ m, (tree m).otp < checked.otp) ∧ Y < Bare.pto F := by
  have a := proved 0 0
  have b := proved 0 2
  obtain ⟨f,hf,sf,pf⟩ := Readback.finite a
  obtain ⟨g,hg,sg,pg⟩ := Readback.finite b
  rw [Set.empty_union] at sf sg
  refine ⟨f ∪ g,hf.union hg,Set.union_subset sf sg,?_,single_proof.2.2,?_⟩
  · exact pf.mono Set.subset_union_left
  have z : Bare.proves (f ∪ g) (screen 1 2).order := pg.mono Set.subset_union_right
  have l : R5TriProbe.R (dst 0 false) < R5TriProbe.R (R5ZHZYCover.branch 0 2) := by
    rw [←R5ZFullPairRank.first]
    exact R5PointAnchor.increasing (R5ZFullPairRank.live 0 true) (by decide : 1 < 2)
  exact ((R5ZHZYMountain.Joint.pair false).trans_lt l).trans_le
    ((R5ZHZYScr.rank 0 2).trans (Bare.otp_le z))

theorem old_floor : seedRank 2 = OmegaY.PTO.rho (y false 0) := by
  have v : R5ZFullPairRank.Copy.t false 0 = (seedWord 2).val :=
    ZeroY.Expr.ext (OneY.Numeric.expandValues_zero _ (R5ZFullPairRank.Copy.w false).legal)
  rw [←R5ZHZYBare.calibrated,v]
  exact bridge _

theorem no_one (n : ℕ) {Q : Declared.Order} (h : Bare.proves (Bare.plus 1) Q) :
    Q.otp < typein lt (gate n) := by
  have a := Bare.global_strict (by decide : 0 < 1) h
  rw [old_floor] at a
  rw [cut_rank]
  exact (a.trans_le ((R5ZFullPairRank.steps false).1.monotone (Nat.zero_le n))).trans
    ((R5ZHZYBare.gap n).1.trans (R5ZHZYBare.gap n).2)
end
end R5ZBareClock
