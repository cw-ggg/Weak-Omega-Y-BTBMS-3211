import R5HighEventsActive
import R5HighEventsPrice

/-! 正高活性在本行当前键之外量化未编码的原价。只查询 R₁ 入选记录。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5HighEvents.Active
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef Function
open R5HighBody R5HighAux.Old OneY.PairPTO.ACA
open R5HighUp (priceIndex)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {z : Obj B}

def midRow {i : Fin (n+6)} {h : Fin (n+2)} (e : i = priceIndex h) : Fin (i.val+1) :=
  ⟨2,by rw [e]; simp only [priceIndex]; omega⟩

def middle {i : Fin (n+6)} {h : Fin (n+2)} (e : i = priceIndex h) : Code K (i.val+1) :=
  .ex (.both (pureCode K _ ((zero_graph _).eq (slot_term 0).graph)).choose
    (R5HighBody.read (midRow e) (fun _ => 0) true 1))

theorem middle_eval {i : Fin (n+6)} {h : Fin (n+2)} (e : i = priceIndex h)
    (T : Oracle K (n+6) B) (t : Time K B) (x : Obj B) (v : Env B) :
    (middle e).eval (earlier T i t) (Hist.cons x v) ↔
      T 2 (toLex fun _ => zero B.H) (chosen B x) := by
  rw [middle,ex_eval]
  simp only [R5HighBody.both_eval,(pureCode K _ ((zero_graph _).eq (slot_term 0).graph)).choose_spec]
  let s := Hist.cons (ordObj B (zero B.H)) (Hist.cons x v)
  change (∃ y, ordObj B (zero B.H) = y ∧ (R5HighBody.read (midRow e) (fun _ => 0) true 1).eval
    (earlier T i t) (Hist.cons y (Hist.cons x v))) ↔ _
  rw [exists_eq_left']
  have a : digits B (toLex (fun _ : Fin (K+1) => zero B.H)) = s ∘ (fun _ => 0) := rfl
  rw [R5HighBody.read_eval _ _ _ a]
  have ne : R5HighAux.index i (midRow e) ≠ i := by
    intro l
    have u : 2 = i.val := congrArg Fin.val l
    rw [e] at u; simp only [priceIndex] at u; omega
  exact and_iff_right fun l => (ne l).elim

def register (cost : Registry K n) : Registry K n := fun i h e =>
  .ex (.both (middle e) (someNum (cost i h e)))

local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {R : RawModel (Tests B.V)} {d : ℕ} {D : R5WCode.Decoder d}
  {A C J Key Size : Type} [LinearOrder A] [LinearOrder C] [LinearOrder J]
  {P : R5WKeys.Parts B.H A J} {F : R5WPrices.Alphabet A C}
  {T : R5HighPrice.Table R D P F K n} {ranks : R5HighPrice.Ranks B.H C K}
  (b : Book T ranks Key Size) (cost : Registry K n)

def Reads (z : Obj B) := ∀ i h e t s x, b.middle x → ∀ j,
  (cost i h e).eval (earlier b.oracle i t)
      (Hist.cons (num B j) (Hist.cons x (R5HighBody.base s z))) ↔
    j < T.len x ∧ T.cost ranks x j = toLex (.inr (toLex (h,s)))

theorem onStage (w : Reads b cost z) (i : Fin (n+6)) (t : Time K B) :
    (stages (register cost) i).eval (earlier b.oracle i t) (R5HighBody.base t z) ↔
      b.grid.Valid (toLex (i,t)) := by
  apply stages_eval (live:=b.live)
  intro h e s
  rw [register,ex_eval]
  simp only [R5HighBody.both_eval,middle_eval,someNum_eval]
  exact exists_congr fun x => and_congr_right fun m => exists_congr fun j => w i h e t s x m j

end
end R5HighEvents.Active
