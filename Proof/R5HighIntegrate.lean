import R5HighIntegrateFirst
import R5HighIntegratePaid
import R5HighIntegrateReads
import R5HighLettersActual
import R5HighUpFinish

/-! 无提取弱岩浆 ω-Y 与普通 BTBMS 的高位互译。先在模型外固定整张表的语法，
再在同一个规范且文字满射的入口内，依次取物理行、字母、支付和读回。 -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000
namespace R5HighIntegrate
open OmegaY.PTO OmegaY.PTO.Gap Thin Reduct HeadClock R5WEqualityWindow
open HeadClock.OldDef (Base Obj)
open R5HighUp R5HighPrice R5WPrices
open R5HighAux.Old (Oracle Stored Solves)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section

def tables (K n : ℕ) := (program (tests K n).cost).plan.bodies.tables

section
variable {B : Base} {K n : ℕ} {z : Obj B} {S : Obj B → Oracle K (n+6) B}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] (e : Entry B.H K n z) (w : Ready B) (chk : Checks B (K+1) n)
  (st : Stored B S) (sol : Solves (tables K n) z (S z))
  (normal : R5HighChoice.Normal (B:=B) e) (onto : R5HighLetters.Onto (B:=B) e)
include w chk st sol normal onto

theorem continues : e.opening.Continues (n+1) K := by
  let cost := (tests K n).cost
  obtain ⟨C,o,t,b,h,_⟩ := R5HighLetters.alphabet w e onto
  letI := o
  have eqn : Solves (program cost).plan.bodies.tables z (S z) := sol
  have ag := R5HighBills.agrees e normal (first e cost) cost
  have ret := back e normal eqn
  have rs := rows e normal st eqn t chk
  have pay := paid e t w st eqn ag rfl ret rs b
  have read := reads e t b st rs h
  obtain ⟨a,r,reg,_⟩ := R5HighBills.paid e t w chk st eqn ag rfl ret b pay read
  let f : Fees (B:=B) e := ⟨C,t,physicalTable e.sound e.complete e.X.names t K n,rfl,a⟩
  exact f.full S normal w chk st eqn r reg (R5HighPoint.correct f S)
    (R5HighBlank.point_eval f S st r)

end

/-- 高位种子的逐项反向严格界。 -/
theorem upper (K n : ℕ) : R5TriProbe.R (R5TriProbe.child (K+1) n) <
    rho (child (root (K+2)) (2*n+60)) := by
  apply R5HighLetters.fromCuts (tables K n)
  intro x
  letI := numOrder x.B.H
  intro _ e normal onto
  exact continues e x.ready x.checks x.storage (x.equations x.z) normal onto

/-- 普通 BTBMS 的实际地址、精确等秩、相邻终词界与两严格初段同构。 -/
theorem seed (K : ℕ) :
    R5TriProbe.follow (BTBMS.seed 3) (R5TriProbe.address (K+1)) = some (R5TriProbe.L (K+1)) ∧
    R5TriProbe.R (R5TriProbe.node (K+1)) = b (K+2) ∧
    termRank K < b (K+2) ∧ b (K+2) < termRank (K+1) ∧
    Nonempty (pred (R5TriProbe.node (K+1)).val ≃r Subrel Before (fun y => Before y (root (K+2)))) :=
  R5HighUp.seed K (upper K)

end
end R5HighIntegrate
