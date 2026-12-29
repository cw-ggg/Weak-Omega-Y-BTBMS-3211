import R5HighCoverInitial
import R5HighPriceEvents

/-! 直接读取第二行零时刻的实选位。分离只在任意给定的旧集上进行。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5HighCover
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WGoodPart R5WArrivals R5WPrices R5HighPrice
open HeadClock.OldDef (Base Obj)
open R5HighAux.Old (Tables Oracle Stored Solves inputs digits)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {z : Obj B} {S : Obj B → Oracle K (n+6) B} {p : Tables K (n+6)}
  (w : R5HighUp.Ready B) (st : Stored B S) (sol : Solves p z (S z))

theorem selected_expr (S : Obj B → Oracle K (n+6) B) (z : Obj B) :
    R5HighUp.Expressed (S z) (selected S z) := by
  let t : R5HighAux.Old.Time K B := toLex fun _ => zero B.H
  refine R5HighUp.Expressed.input (R5HighBody.read 2 Fin.val true (K+1)) (digits B t) z ?_
  intro x
  have e : digits B t = inputs (digits B t) x z ∘ Fin.val := by
    funext j
    simp only [R5HighAux.Old.inputs,comp_apply,dif_pos j.isLt]
  rw [R5HighBody.read_eval _ _ _ e,show inputs (digits B t) x z (K+1) = x by simp [R5HighAux.Old.inputs]]
  rfl

local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {R : RawModel (Tests B.V)} {D : R5WCode.Decoder (K+1)}
  {A C J : Type} [LinearOrder A] [LinearOrder C] [LinearOrder J]
  {P : R5WKeys.Parts B.H A J} {F : Alphabet A C} {T : Table R D P F K n}

include w st sol
theorem active : ActiveTest (T.active (selected S z) (selected_def st z)) := by
  have s : Test B.H {BoundedDef.old} (selected S z) := by
    refine Test.unary (selected_def st z) ?_
    intro a
    obtain ⟨b,h⟩ := R5HighUp.trace w st sol (selected_expr S z) a
    exact ⟨b,fun x m => (h _).trans (and_iff_right m)⟩
  exact ((s.fst BoundedDef.nat).and (.ofDef (R5WFreeze.Safe.active R T.names))).congr
    fun x => (Table.active_iff (T:=T) (selected_def st z) x.1 x.2).symm

variable (len : T.len = R5WKeys.lengthAt R B.H) (clear : R5HighEvents.Book.Clear T)
  (rows : ∀ x, selected S z x → T.Row x) (b : Letters P F)
local notation "audit₀" => Actual.audit (Table.actual (selected_def st z) len clear rows)

theorem middleInitial (sm : ∀ j : Fin (K+1), SmallLetters audit₀ b j.succ)
    (stop : ∀ j : Fin (K+1), NoLetters audit₀ b j.succ) :
    ∀ j : Fin (K+1), Initial audit₀ b j.succ := by
  obtain ⟨_,h,_⟩ := w.names.arithmetic
  exact fun j => initial w.fuse _ _ _ h (active w st sol) (sm j) (stop j)
end
end R5HighCover
