import R5HighBillsPrior
import R5HighBlankPoint

/-! 首切只到达零价。先解释首游标，继而把实选回传赋给实物行。 -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 11000
namespace R5HighIntegrate
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef Function
open R5HighBody R5HighAux.Old R5HighUp R5HighEvents R5HighRoot R5HighPoint
open R5HighChoice (full)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {S : Obj B → Oracle K (n+6) B} {z : Obj B}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] (e : Entry B.H K n z) (cost : Active.Registry K n)
local notation "atZero" => (R5HighRoot.Syntax.empty K B)

theorem free (x : Obj B) (j : Num B.V) :
    (paid (R5HighBlank.blank K) (safe cost) 0).eval atZero (args j x (bottom K B) z) ↔
    j < e.X.cut x := by
  let G := Grid.actual (B:=B) (K:=K) (n:=n) (fun _ => False)
  have early : ¬(high (safe cost) 0).eval atZero (args j x (bottom K B) z) := by
    erw [high,Active.someRow_eval]
    rintro ⟨h,t⟩
    obtain ⟨l,_⟩ := (Active.gate_eval _ _ _).mp t
    have : h.val + 3 ≤ 0 := l
    omega
  have bare : (bareDue (n:=n) 0).eval atZero (args j x (bottom K B) z) ↔
      j = (BareNumbers.numbers B.H).zero := by
    refine (bareDue_eval G.first j x z).trans ?_
    rw [← G.bill_free,G.bill_strict.le_iff_le]
    refine ⟨fun l => ?_,?_⟩
    · exact Sum.inl.inj (toLex.injective (le_antisymm l (Grid.free_le _)))
    rintro rfl
    exact le_rfl
  erw [paid,alt_eval,or_iff_left early,R5HighBody.both_eval,untable_eval,bare]
  change _ ↔ j < R5WFreeze.firstIndex B.H (R5WFreeze.clear e.R e.X.names x)
  rw [R5WFreeze.firstIndex,lt_min_iff,Book.first_num]
  exact and_congr ((R5HighBlank.lookup K 1).choose_spec ⟨B,K,n,z,e⟩ atZero
    (j,x,R5HighBody.base (bottom K B) z)) Iff.rfl

theorem first (x : Obj B) (j : Num B.V) :
    (point (R5HighBlank.blank K) cost 0).eval atZero (args j x (bottom K B) z) ↔
    e.X.cut x = j := by
  erw [point,scan,seek_eval]
  simp only [free e cost]
  constructor
  · exact fun h => le_antisymm (le_of_not_gt h.1) (le_of_not_gt fun l => lt_irrefl _ (h.2 _ l))
  rintro rfl
  exact ⟨lt_irrefl _,fun _ l => l⟩

abbrev program (cost : Active.Registry K n) := full cost (point (R5HighBlank.blank K) cost)

variable {cost} (normal : R5HighChoice.Normal (B:=B) e) (st : Stored B S)
  (sol : Solves (program cost).plan.bodies.tables z (S z))
include normal sol

theorem back : ∀ x, R5HighPrice.selected S z x → (e.X.slice e.key).selected x :=
  R5HighBills.back e normal (first e cost) sol

include st in
theorem rows {C : Type} [LinearOrder C] (t : R5WPrices.Trim e.order (R5WPrices.pureZero e.sound e.X.names) C)
    (chk : Checks B (K+1) n) : ∀ x, R5HighPrice.selected S z x →
      (R5HighPrice.physicalTable e.sound e.complete e.X.names t K n).Row x :=
  R5HighBills.rows e t chk st sol (R5HighBills.agrees e normal (first e cost) cost) rfl
    (back e normal sol)

end
end R5HighIntegrate
