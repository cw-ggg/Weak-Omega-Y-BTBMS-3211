import R5ZCantorLiftFrontierDecide
import R5ZEvenTermFamily
import R5ZEvenBodyTrace
/-! A stable ordinary child whose own root has three bare slots, with any
number of pairs below that root. The earlier extension cannot read it. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 21000
namespace R5Z.Cantor.Queries.LiftRun.Deep
open R5ZEvenBody (table)
open R5ZSelfTerm (letter_none atom_none)
open R5ZHeadWF (yFace bFace)
open Heads (Forward Backward)
open Weak (Word)
open BTBMS (Forest)

theorem target (k : ℕ) : Full.Native (table k) (R5ZEvenBody.head k) := by
  have h := R5ZEvenBody.real k
  refine ⟨?_,R5ZEvenBody.blocks k,h,R5ZEvenBody.stable_head k,R5ZSiteSweep.rootB h,R5ZEvenBody.support k⟩
  obtain ⟨x,e⟩ := R5ZEvenBody.native k
  rw [Fixed,e,b_score]
  exact (R5ZFan.leaf_iff _).mp (by rw [←e];exact ⟨R5ZEvenBody.strong k,by simp [R5ZEvenBody.table,R5ZEvenBody.rows,R5ZFan.rootBT]⟩)

theorem skip_read (k : ℕ) : Self.bPort.read (R5ZEvenBody.head k) = none := by
  have a : R5ZFullTowerBT.inflateHead (R5ZEvenBody.head k) = none := by
    rw [R5ZFullTowerBT.inflateHead,R5ZEvenBody.decoded,if_pos rfl]
    cases k <;> rfl
  have b : R5ZStableLineBT.read (R5ZEvenBody.head k) = none := by
    rw [R5ZStableLineBT.read,R5ZStableLineBT.headIndex,R5ZEvenBody.decoded,if_pos rfl]
    cases k <;> rfl
  have c : R5ZFullBTPair.read (R5ZEvenBody.head k) = none := by
    rw [R5ZFullBTPair.read,R5ZEvenBody.decoded,if_pos rfl]
    cases k <;> rfl
  have d : R5ZSelfPassBT.inflateHead (R5ZEvenBody.head k) = none := by
    simp only [R5ZSelfPassBT.inflateHead,R5ZEvenBody.decoded,R5ZEvenBody.stable_head]
    cases k with
    | zero => rfl'
    | succ k => rfl
  simp only [Self.bPort,Tower.bPort,Full.bPort,a,b,c,d];rfl

theorem missingB {k : ℕ} (g : Forward) {j : Backward} (e : j (R5ZEvenBody.head k) = none) :
    Heads.fromBT g j (table k) = none := by
  have h := target k
  have d : bFace.dense (R5ZEvenBody.head k) = some (R5ZEvenBody.head k) := by
    apply Heads.ordinary_model.law.identity _ h.real
    change ∀ t ∈ Queries.ordinary.support (R5ZEvenBody.head k), _
    rw [h.support];simp
  have u : Heads.letterB j (R5ZEvenBody.head k) [] = none :=
    letter_none (d:=R5ZEvenBody.head k) (A:=Site.bSite) (D:=Site.ySite) (G:=yFace) h.tree d e []
  have v : towardY (Heads.letterB j) (table k) = none :=
    atom_none Codec.forests_ok ordinary_step h.fixed h.blocks h.support u _
  rw [Heads.fromBT,checkBT,v];rfl

theorem earlier (k : ℕ) : Even.bPort.read (R5ZEvenBody.head k) = none := by
  have e : R5ZEvenBT.read (R5ZEvenBody.head k) = none := by
    cases v : R5ZEvenBT.read (R5ZEvenBody.head k) with
    | none => rfl
    | some ts =>
      obtain ⟨m,e,_⟩ := R5ZEvenBT.read_range.mp v
      have w := congrArg R5ZStableBT.decodeHead e
      rw [R5ZEvenBody.decoded,R5ZEvenBT.decoded] at w
      have j := congrArg (fun d : Forest => (d.cols[3]?).map List.length) w
      have v : (R5ZEvenBT.table m).cols[3]?.map List.length ≠ some 3 := by
        match m with
        | 0 => decide +kernel
        | 1 => decide +kernel
        | n+2 => change some (2 : ℕ) ≠ some 3;decide
      exact (v j.symm).elim
  simp only [Even.bPort,skip_read,e];rfl

theorem missed (k n : ℕ) : Even.toY n (table k) = none :=
  missingB (R5ZTipDepth.run yRun bRun Even.weakMachine n)
    (j:=R5ZTipDepth.run bRun yRun Even.ordinaryMachine n)
    (R5ZSelfTerm.unread (P:=Even.ordinaryMachine) (target k).stable (earlier k) n)
end R5Z.Cantor.Queries.LiftRun.Deep
