import R5HighCheap
import R5HighExact
import R5HighBillsLedger

/-! 在选择旧部模型以前固定句法。三式用同一个实选表和同一套截短字母。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
namespace R5HighIntegrate
open OmegaY.PTO.Gap Thin Reduct HeadClock Function OneY.PairPTO.ACA
open HeadClock.OldDef (Base Obj)
open R5HighPrice R5WPrices R5HighUp
open R5HighAux.Old (Oracle Stored)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section

def tests (K n : ℕ) : R5HighBills.Syntax K n :=
  ⟨R5HighExact.exact K,R5HighCheap.earlier K,fun r => R5HighCheap.start K r (n:=n)⟩

variable {K n : ℕ} {B : Base} {S : Obj B → Oracle K (n+6) B} {z : Obj B}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] (e : Entry B.H K n z) {C : Type} [LinearOrder C]
  (t : Trim e.order (pureZero e.sound e.X.names) C) (b : Letters e.split t.alpha)
  (st : Stored B S)
  (rows : ∀ x, selected S z x → (physicalTable e.sound e.complete e.X.names t K n).Row x)

theorem reads (h : R5HighLetters.Reads e t b) : (tests K n).Reads e t b st rows := by
  have u := Table.actual (selected_def st z) rfl (R5HighCover.clear e t) rows
  exact ⟨R5HighExact.graph_eval e t b u h,R5HighCheap.earlier_eval e t u,
    R5HighCheap.sheet_eval e t u⟩

end
end R5HighIntegrate
