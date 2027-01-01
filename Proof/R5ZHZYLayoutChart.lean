import R5ZHZYLayoutStamp
import R5ZHZYLayoutRead
import R5ZHZYScanStamp
/-! 在有限个整块和尾位上合成实切的外层有界图。 -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5ZHZYLayout
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister BoundedDef HullTriangle R5ZHZYScan R5ZHZYScan.Times
open R5ZHZYCover.Price R5ZHZYCover.Price.Shape
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A B C : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder A] [LinearOrder B] [LinearOrder C] {k b : ℕ}
  {D : R5WCode.Decoder 1} {P : R5WKeys.Parts H A B} {F : R5WPrices.Alphabet A C} {Y : R5WChart.Rows H}
  (a : R5WPrices.Audit R D P F Y) (s : Quota (R := R) (Y := Y) (F := F) (P := P) (k+1) b)
  (pi : (Num V → WithBot C) → O H)
  (coord : Eval V {fun w : Y.Occ => (Y.ticket w).val} mark (fun w => pi (a.tails w 1)))
  (G : Grid H (k+2))
local notation "idx" => R5ZHZYCover.Price.index a s pi

include coord in
theorem paid_def {Γ : Set (X → U)} (side : Bool) (x : X → Y.Occ) (y : X → U)
    (t : Term Γ (fun z => (Y.ticket (x z)).val)) (d : Term Γ y) :
    Def V Γ (fun z => G.stamp (bill (idx (x z)) side) = y z) := by
  have core : Def V Γ (fun z => ∃ i : Fin (k+1), ∃ q : O H,
      idx (x z) = toLex (.inl (toLex (i,q))) ∧
      G.atPos (toLex (i.succ,point (toLex (q,side)))) = y z) := by
    refine Def.any H.height fun i => Def.ex (S := fun z : X × O H => idx (x z.1) = toLex (.inl (toLex (i,z.2))) ∧
      G.atPos (toLex (i.succ,point (toLex (z.2,side)))) = y z.1) ?_ (HullTriangle.bounded H)
    refine (read_core a s pi coord i (x := x ∘ Prod.fst) (t.fst mark) (q := Prod.snd) (Term.snd _ _)).and ?_
    exact G.side_read i.succ side (x := Prod.snd) (eq_mark (x := fun z : (X × O H) × O H => z.1.2)
      (y := Prod.snd) ((Term.snd _ _).fst _) (Term.snd _ _)) (d.fst _)
  have tail : Def V Γ (fun z => ∃ r : Fin (b+1), idx (x z) = toLex (.inr r) ∧
      G.tail (endPos r side).val = y z) :=
    Def.any H.height fun r => (read_tail a s pi r (x := x) t).and (Def.eq (Term.const _) d)
  refine (core.or tail).congr fun z => ⟨?_,?_⟩
  · rintro (⟨i,q,h,e⟩|⟨r,h,e⟩) <;> rw [h] <;> exact e
  intro h
  generalize idx (x z) = p at *
  obtain ⟨p,rfl⟩ := toLex.surjective p
  cases p with
  | inl p =>
    obtain ⟨⟨i,q⟩,rfl⟩ := toLex.surjective p
    exact .inl ⟨i,q,rfl,h⟩
  | inr r => exact .inr ⟨r,rfl,h⟩

def chart : Times.Chart idx where
  stamp := G.stamp
  bound := G.tail (2*(b+1)+1)
  inside e := G.bounded_stamp e.val
  lt e f := G.order e.val f.val
  empty side _ _ t d := G.side_read 0 side t d
  paid := paid_def a s pi coord G

def layout (gl : Bare.Global H (k+2)) : Times.Layout idx :=
  (chart a s pi coord (Classical.choice (grid gl))).layout
end
end R5ZHZYLayout
