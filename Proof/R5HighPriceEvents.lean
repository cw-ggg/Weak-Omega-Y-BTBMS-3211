import R5HighPriceOrder
import R5HighEvents

/-! 用已存的 R₁ 位构造实事件表。中切定义不依赖后面的价格或事件判定。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5HighPrice
open OmegaY.PTO.Gap Thin Reduct HeadClock BoundedDef HullTriangle Function
open HeadClock.OldDef (Base Obj)
open R5HighAux.Old R5HighCuts R5WDescent OneY.PairPTO.ACA R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {R : RawModel (Tests B.V)} {K n : ℕ} {D : R5WCode.Decoder (K+1)}
  {A C J Key Size : Type} [LinearOrder A] [LinearOrder C] [LinearOrder J]
  {P : R5WKeys.Parts B.H A J} {F : R5WPrices.Alphabet A C}
  {T : Table R D P F K n} {S : Obj B → Oracle K (n+6) B}

def selected (S : Obj B → Oracle K (n+6) B) (v x : Obj B) :=
  S v 2 (toLex fun _ => zero B.H) (R5HighBody.chosen B x)

omit [Zero (Num B.V)] in
theorem selected_def (st : Stored B S) (v : Obj B) : Def B.V {old} (selected S v) :=
  R5HighBody.chosen_bound st 2 (t:=fun _ => toLex fun _ => zero B.H) (z:=fun _ => v)
    (x:=id) (fun _ => Term.const _) (Term.const _) (.inl rfl)

theorem eventBook (st : Stored B S) (v : Obj B) (start : Slice B.H) (pool : Obj B → Prop)
    (key : Obj B → Num B.V → Key) (size : Obj B → Size)
    (len : T.len = R5WKeys.lengthAt R B.H) (clear : R5HighEvents.Book.Clear T)
    (rows : ∀ x, selected S v x → T.Row x) (c : R5WPrices.Letters P F)
    (init : ∀ a : Fin (K+1), Initial (Table.actual (selected_def st v) len clear rows).audit c a.succ) :
    ∃ z : Ranks B.H C K,
      let b : R5HighEvents.Book T z Key Size := ⟨S v,start,pool,key,size,len⟩
      (∀ x, b.middle x → T.ready z x) ∧ b.Graph := by
  obtain ⟨z,reg,g⟩ := graphOfInitial (selected_def st v) len clear rows c init
  exact ⟨z,reg,g⟩

end
end R5HighPrice
