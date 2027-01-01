import R5ZFrontFreshChild
import R5ZFrontFreshPort
import R5ZCantorLiftFrontierReadings

/-! 接回普通侧候选。逐槽供料、对应装配、机器写出分别陈述。 -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace R5ZFrontFresh
open BTBMS R5Z.PhysBT R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipDepth (Machine Port forward sourceB)
open R5ZFrontBTGate (Provisional)
open R5ZFrontBTReturn (Prepared Layout Covers covers level PaidRows FlatFee ChargedRows Logged)
open Frontier (OutB Trace Trees)
open Weak (Word)
variable {P : Machine Word Forest} {p : Port Word} {q : Port Forest} {x : Word}
  {H J : Forest} {l : Trees Word} {r : Trees Forest} {n z : ℕ} {R : Stack}

theorem outB (s : Provisional H) (c : Covers P.dst (level P x)) (d : Prepared H J)
    (a : Layout H P.dst (level P x) r 1 J.cols.tail) (h : Table 1 J.cols.tail) : OutB P x H r :=
  ⟨s,prepared_test d h,c,J,d,a⟩

theorem outB_port (s : Provisional H) (d : Prepared H J)
    (a : Layout H (sourceB q) (level (forward p q) x) r 1 J.cols.tail) (h : Table 1 J.cols.tail) :
    OutB (forward p q) x H r := outB s (covers q.key q.depth _) d a h

theorem outB_write (s : Provisional H) (d : Prepared H J)
    (a : Layout H (sourceB q) (level (forward p q) x) r 1 J.cols.tail)
    (w : R5ZSelfPacketBT.writeBT n r = some J) : OutB (forward p q) x H r :=
  outB_port s d a (written w)

theorem outB_paid (s : Provisional H) (d : Prepared H J) (h : PaidRows FlatFee 1 J.cols.tail) :
    OutB (forward p q) x H r :=
  outB_port s d (.rows h (fun _ _ v f => .flat f (by omega))) (paid h)

theorem outB_charged (s : Provisional H) (d : Prepared H J)
    (w : R5ZSelfPacketBT.writeBT n r = some J) (u : ChargedRows r) : OutB (forward p q) x H r :=
  outB_paid s d (R5ZFrontBTReturn.wrote_rows w u)

theorem outB_input (g : Trace yRun bRun (forward p q) x H l r) (s : Provisional H)
    (d : Prepared H J) (w : R5ZSelfPacketBT.writeBT n r = some J) (u : ChargedRows l) :
    OutB (forward p q) x H r := by
  obtain ⟨log,m⟩ := g.move
  have logged : Logged (forward p q) x l r log := m
  exact outB_charged s d w (logged.charged u)

theorem outB_self (g : Trace yRun bRun (forward p Self.bPort) x H l r) (s : Provisional H)
    (d : Prepared H J) (a : Layout H (sourceB Self.bPort) (level (forward p Self.bPort) x) r 1 J.cols.tail) :
    OutB (forward p Self.bPort) x H r :=
  ⟨s,(R5ZFrontBTWindow.window_iff s.toShape).mp (port_window s g.write),
    covers Self.bPort.key Self.bPort.depth _,J,d,a⟩

theorem fee_table (rows : ∀ P a T, R = P ++ a::T → ∀ e ∈ a, e.2 ≠ Tree.empty → Fee (z+P.length) e.2) :
    Table z R := by
  intro P a T e i F m
  by_cases v : F = Tree.empty
  · subst F;exact bare _
  exact (rows P a T e (i,F) m v).capped

theorem outB_fees (s : Provisional H) (d : Prepared H J)
    (a : Layout H (sourceB q) (level (forward p q) x) r 1 J.cols.tail)
    (rows : ∀ P b T, J.cols.tail = P ++ b::T → ∀ e ∈ b, e.2 ≠ Tree.empty → Fee (1+P.length) e.2) :
    OutB (forward p q) x H r := outB_port s d a (fee_table rows)

end R5ZFrontFresh
