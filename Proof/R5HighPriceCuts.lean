import R5HighPrice
import R5HighEventsChange

/-! 实价左右切对所有幸存行的同步阈值。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5HighPrice
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open R5WChanges R5WPrices R5HighEvents R5WDescent HeadClock.OldDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {R : RawModel (Tests B.V)} {d K n : ℕ} {D : R5WCode.Decoder d}
  {A C J Key Sz : Type} [LinearOrder A] [LinearOrder C] [LinearOrder J]
  {P : R5WKeys.Parts B.H A J} {F : Alphabet A C}
  {T : Table R D P F K n} {z : Ranks B.H C K} {G : Grid K n B}
  {Y : G.E → Fibre B.H Key Sz} {c : Carrier Y} {u e : G.E} {x : Obj B}

namespace Table

def tariff (T : Table R D P F K n) (z : Ranks B.H C K) (G : Grid K n B) : Tariff G :=
  ⟨T.len,T.cost z⟩

variable (w : (T.tariff z G).Laws c)
  (rows : ∀ e x, (Y e).member x → T.Row x)
  (reg : ∀ x, c.chosen G.mid x → T.ready z x)

include reg in
theorem registered {i : Num B.V} (a : G.bill (T.cost z x i) ≤ e.val) (h : (Y e).member x)
    (l : i < T.len x) {y : Obj B} (s : (Y e).member y) {j : Num B.V} (r : j < T.len y)
    (p : ¬ T.blank x i) (q : ¬ T.blank y j) : T.covered z x i ∧ T.covered z y j := by
  rw [cost,if_neg p,Grid.bill,Grid.free,if_neg (fun t => Sum.inr_ne_inl (toLex.injective t))] at a
  have b : G.mid < e := (G.high_gt _ _).trans_le a
  exact ⟨reg _ (c.earlier _ _ h _ b) _ l p,reg _ (c.earlier _ _ s _ b) _ r q⟩

include w rows reg in
theorem right {i : Num B.V} (h : (Y e).member x) (l : i < T.len x)
    (a : G.bill (T.cost z x i) = e.val) {y : Obj B} (s : (Y e).member y)
    {j : Num B.V} (r : j < T.len y) :
    j < (T.tariff z G).point e y ↔ ¬ Diff (T.full x i) (T.full y j) := by
  rw [w.point_iff s]
  change (j < T.len y ∧ G.bill (T.cost z y j) ≤ e.val) ↔ _
  rw [and_iff_right r,← a,G.bill_strict.le_iff_le,← not_lt]
  exact not_congr ((rows _ _ h).cost_lt (rows _ _ s) l r (registered reg a.le h l s r))

include w rows reg in
theorem threshold (l : u < e) (adj : ∀ t, t < e → t ≤ u) (h : (Y e).member x)
    (m : (T.tariff z G).point u x ≠ (T.tariff z G).point e x) :
    let i := (T.tariff z G).point u x
    i < T.len x ∧ ∀ y, (Y e).member y → ∀ j, j < T.len y →
      (j < (T.tariff z G).point u y ↔ Diff (T.full y j) (T.full x i)) ∧
      (j < (T.tariff z G).point e y ↔ ¬ Diff (T.full x i) (T.full y j)) := by
  intro i
  obtain ⟨b,v⟩ := w.threshold l adj h m
  obtain ⟨a,_,eq⟩ := w.change l adj h m
  have bill : G.bill (T.cost z x i) = e.val := (G.bill_active a).trans (congrArg Subtype.val eq.symm)
  refine ⟨b,fun y s j r => ⟨(v y s j r).1.trans ?_,right w rows reg h b bill s r⟩⟩
  exact (rows _ _ s).cost_lt (rows _ _ h) r b (fun q p => (registered reg bill.le h b s r p q).symm)

end Table
end
end R5HighPrice
