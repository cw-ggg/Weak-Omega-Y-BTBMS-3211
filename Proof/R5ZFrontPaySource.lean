import R5ZFrontPaySourceExact
import R5ZFrontPaySourceTower
import R5ZFrontPaySourceTurn
import R5ZCantorLiftSelfExtend
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5ZFrontPaySource
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.OY.Projection R5Z.OY.Physical R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee R5Z.Outer
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed Positive
open R5ZFrontYReturn (Live Written)
open R5ZFrontRetreat
open OneY.Normalization (push)
variable {A : Table} {x q d m i j n : ℕ} {g h H : Addr} {σ : Atlas}

open R5ZStableScanY (Y)
open R5ZFullPairRank (headB diagonal finiteB stableB)
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipDepth (backward Machine limit resolve)
open R5ZHeadWF (bFace yFace)

abbrev towerMachine := backward Tower.bPort Tower.yPort
abbrev selfMachine := backward Self.bPort Self.yPort

/-- Applies also to a machine extending both ports and increasing fuel.
    The assembled head and grants are fixed before choosing the callback. -/
theorem native {P : Machine BTBMS.Forest Y} (e : Self.Extends towerMachine P) (k : ℕ) :
    bRun.Level bFace 0 (headB k true) ∧ ∃ H w, Settled w H ∧
    (∀ f, resolve bRun yRun P f (headB k true) = some H) ∧
    limit bRun yRun P (headB k true) = some H ∧
    (∃ l r, Frontier.Trace bRun yRun P (headB k true) H l r) ∧
    Frontier.OutY P (headB k true) H := by
  obtain ⟨H,u,_⟩ := diagonal k
  obtain ⟨H',w,_,_,_,j,s⟩ := tower k
  obtain rfl : H = H' := List.singleton_inj.mp (u.blocks.symm.trans j)
  have a : ∀ f, resolve bRun yRun P f (headB k true) = some H :=
    fun f => e.resolve _ _ _ _ _ (Tower.crossing u (fun _ => none) f).2
  have stable : bRun.stable (headB k true) = true := stableB k true
  have y : yRun.stable H = true := u.stable
  have fin : limit bRun yRun P (headB k true) = some H := by
    rw [R5ZTipDepth.equation,R5ZTipDepth.step,LiftRun.step,if_pos stable,a]
    simp [y]
  exact ⟨⟨finiteB k true,stable⟩,H,w,s,a,fin,(Frontier.traces stable).mp fin,
    w,s.written,s.entries _,retreat s.written s.pays⟩

theorem actual (k : ℕ) : ∃ H w, Settled w H ∧ limit bRun yRun selfMachine (headB k true) = some H ∧
    Frontier.OutY selfMachine (headB k true) H := by
  obtain ⟨_,H,w,a,_,v,_,u⟩ := native Self.bExt k
  exact ⟨H,w,a,v,u⟩

open R5ZFrontYEntries.Write (readRows)
variable {u : Expr} {W : Weak.Word} {f : ℕ → Grant}

theorem settled_iff (w : Written u W) (e : readRows W = body n f) :
    Settled u W ↔ Checks (code u) f := by
  have r := (rendered w e).1
  have a := relative w.input.first
  have o := code_order u
  exact ⟨fun t => (r.payments_iff w).mp t.pays,fun c =>
    ⟨w,(r.payments_iff w).mpr c,r.kept a o,fun _ _ h => r.access a o h,r.entries a o rfl⟩⟩

open R5ZTipDepth (Port)

/-- The paired-segment and direct-reading hypotheses are independent of
    the weak-side payment. Checks supplies all of the latter. -/
theorem candidate {p : Port Weak.Word} {q : Port BTBMS.Forest}
    {U : Weak.Word → Prop} {V : BTBMS.Forest → Prop} {y : BTBMS.Forest}
    {l : Frontier.Trees BTBMS.Forest} {r : Frontier.Trees Weak.Word}
    (o : Frontier.Graded p q U V) (k : Frontier.First (bRun.Level bFace 0) V y)
    (b : Frontier.Direct bRun yRun bFace yFace (backward q p) y W l r)
    (w : Written u W) (e : readRows W = body n f) (c : Checks (code u) f) :
    Frontier.Candidate bRun yRun bFace yFace (backward q p) V y W :=
  o.issueB k b (((rendered w e).1.out_iff w _ _).mpr c)

end R5ZFrontPaySource
