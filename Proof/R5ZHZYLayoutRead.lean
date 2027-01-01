import R5ZHZYLayoutCount
/-! 实票上直接识别 Price.index 的两个分支。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZHZYLayout
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WPrices R5ZHZYCover.Price
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A B C : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder A] [LinearOrder B] [LinearOrder C] {m b : ℕ}
  {D : R5WCode.Decoder 1} {P : R5WKeys.Parts H A B} {F : Alphabet A C} {Y : R5WChart.Rows H}
  (a : Audit R D P F Y) (s : Quota (R := R) (Y := Y) (F := F) (P := P) m b)
  {Γ : Set (X → U)} {x : X → Y.Occ}

open Bare.Endpoint.Local in
omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem ticket_count (f : Old V → Num V → Num V)
    (readout : Calc H (BoundedDef.up {old} nat) (fun z => f z.1 z.2)) (n : ℕ)
    (t : BoundedDef.Term Γ (fun z => (Y.ticket (x z)).val)) :
    BoundedDef.Def V Γ (fun z => f (x z).val.1 (x z).val.2 = num H n) := by
  have h := ticket_test Y (fun r i _ => f r i = num H n)
    (((Eval.num_eq readout (Eval.constant H (num H n))).forget).fst old)
  apply h.comp (fun z => (x z,NatPlus.wObj H))
  rintro _ (rfl|⟨⟨g,e⟩,rfl⟩)
  · exact BoundedDef.Term.const _
  obtain rfl : g = fun x => (Y.ticket x).val := e
  exact t

open Bare.Endpoint.Local in
theorem read_high (n : ℕ) (t : BoundedDef.Term Γ (fun z => (Y.ticket (x z)).val)) :
    BoundedDef.Def V Γ (fun z => (shapes a s (x z)).high.length = n) := by
  have v : Term H {old} (old (V := V)) := .inl rfl
  have j := R5WKeys.apply_test R a.names Raw.PR.id.succ
    (Eval.number H (a := Prod.snd) (Term.snd H {old (V := V)} nat))
  have h := ticket_count (x := x) (fun r i => offset R D a.names a.test 0 r (R.S i))
    (offset_def R D a.names a.test 0 (x := Prod.fst) (v.fst _) j) n t
  exact h.congr fun _ => (high_count a s _ n).symm

open Bare.Endpoint.Local in
include a in
theorem read_size (n : ℕ) (t : BoundedDef.Term Γ (fun z => (Y.ticket (x z)).val)) :
    BoundedDef.Def V Γ (fun z => size R D H (x z).val.1 (R.S (x z).val.2) = num H n) := by
  have v : Term H {old} (old (V := V)) := .inl rfl
  have j := R5WKeys.apply_test R a.names Raw.PR.id.succ
    (Eval.number H (a := Prod.snd) (Term.snd H {old (V := V)} nat))
  exact ticket_count (x := x) (fun r i => size R D H r (R.S i))
    (size_def R D a.names (x := Prod.fst) (v.fst _) j) n t

open BoundedDef HullTriangle

variable (pi : (Num V → WithBot C) → O H)

local notation "idx" => R5ZHZYCover.Price.index a s pi

theorem read_tail (r : Fin (b+1)) (t : Term Γ (fun z => (Y.ticket (x z)).val)) :
    Def V Γ (fun z => idx (x z) = toLex (.inr r)) := by
  refine ((read_high a s (x := x) m t).and (read_size a (x := x) (m+r.val) t)).congr ?_
  intro z
  unfold R5ZHZYCover.Price.index Shape.code
  split <;> rename_i h
  · exact iff_of_false (fun e => h.ne e.1) (by simp)
  have e := le_antisymm (shapes a s (x z)).quota (le_of_not_gt h)
  rw [and_iff_right e,toLex.injective.eq_iff,Sum.inr.injEq]
  exact (tail_count a s _ e r).symm

theorem read_core (coord : Eval V {fun w : Y.Occ => (Y.ticket w).val} mark (fun w => pi (a.tails w 1)))
    (i : Fin m) (t : Term Γ (fun z => (Y.ticket (x z)).val)) {q : X → O H}
    (d : Term Γ (fun z => mark (q z))) :
    Def V Γ (fun z => idx (x z) = toLex (.inl (toLex (i,q z)))) := by
  have w : Def V Γ (fun z => pi (a.tails (x z) 1) = q z) := by
    apply Def.comp coord (fun z => (x z,q z))
    rintro _ (rfl|⟨⟨g,e⟩,rfl⟩)
    · exact d
    obtain rfl : g = fun x => (Y.ticket x).val := e
    exact t
  refine ((read_high a s (x := x) i.val t).and w).congr ?_
  intro z
  unfold R5ZHZYCover.Price.index Shape.code
  split <;> rename_i h
  · rw [toLex.injective.eq_iff,Sum.inl.injEq,toLex.injective.eq_iff,Prod.mk.injEq,Fin.ext_iff]
  exact iff_of_false (fun e => h (e.1.trans_lt i.isLt)) (by simp)
end
end R5ZHZYLayout
