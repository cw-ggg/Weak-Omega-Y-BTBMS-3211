import R5WHistoryShift
import R5WKeysInk
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WKeys
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool R5WFreeze R5WChanges Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder A] [LinearOrder B]
variable (names : BareRun.Named H) {x y : X → Old V} {i j u v : X → Num V}

abbrev Glyph (H : HeadData V) := (Num V ×ₗ Num V) ×ₗ O H

def glyph (H : HeadData V) (x : Old V) (w : Num V) : Glyph H :=
  toLex (toLex (R.left w,R5WHistory.diff R (R.pair (R.right w) (phys R (address R H x)))),ink R H x (R.right w))

def text (H : HeadData V) (x : Old V) (w k : Num V) : WithBot (Glyph H) :=
  @ite _ (k < len R w) (propDecidable _) (↑(glyph R H x (get R w k))) ⊥

include names in
theorem get_test (l : Calc H Γ i) (r : Calc H Γ u) : Calc H Γ (fun z => get R (i z) (u z)) :=
  apply_test R names (show Raw.PR readCell from compute_pr _ _) (pair_test R names l r)

include names in
theorem glyph_test (a : Term H Γ (old ∘ x)) (b : Term H Γ (old ∘ y)) (l : Calc H Γ i) (r : Calc H Γ j) :
    PairTest H Γ (fun z => glyph R H (x z) (i z)) (fun z => glyph R H (y z) (j z)) := by
  have left := num_test R names (apply_test R names Raw.PR.id.left l) (apply_test R names Raw.PR.id.left r)
  have leftP := apply_test R names Raw.PR.id.right l
  have rightP := apply_test R names Raw.PR.id.right r
  have ax := (Safe.column_read R names phys_pr).comp (Θ := Γ) x (by rintro _ rfl;exact a)
  have by' := (Safe.column_read R names phys_pr).comp (Θ := Γ) y (by rintro _ rfl;exact b)
  have mid := num_test R names (apply_test R names R5WHistory.diff_pr (pair_test R names leftP ax))
    (apply_test R names R5WHistory.diff_pr (pair_test R names rightP by'))
  have p := ink_test R names a leftP
  have q := ink_test R names b rightP
  exact (left.lex mid).lex ⟨mark_lt p q,mark_lt q p⟩

include names in
theorem text_test (a : Term H Γ (old ∘ x)) (b : Term H Γ (old ∘ y)) (l : Calc H Γ i) (r : Calc H Γ j)
    (t : Calc H Γ u) : PairTest H Γ (fun z => text R H (x z) (i z) (u z))
      (fun z => text R H (y z) (j z) (u z)) := by
  have e := glyph_test R names a b (get_test R names l t) (get_test R names r t)
  exact e.pad (lt_test R names t (apply_test R names (len_pr Raw.PR.id) l))
    (lt_test R names t (apply_test R names (len_pr Raw.PR.id) r))

structure TextOrder (H : HeadData V) (A : Type) [LinearOrder A] where
  weight : Old V → Num V → A
  cmp : ∀ x y i j, weight x i < weight y j ↔ Diff (text R H x i) (text R H y j)
  same : ∀ x y i j, weight x i = weight y j ↔ text R H x i = text R H y j

include names in
theorem order : ∃ (A : Type) (_ : LinearOrder A), Nonempty (TextOrder R H A) := by
  let row := fun z : Old V × Num V => text R H z.1 z.2
  have t (x y : Old V × Num V) : Def H {nat} (fun k => row x k < row y k) :=
    (text_test R names (Γ := {nat}) (x := fun _ => x.1) (y := fun _ => y.1) (Term.const H (.old x.1.property))
      (Term.const H (.old y.1.property)) (Eval.constant H x.2) (Eval.constant H y.2)
      (Eval.number H (a := id) (.inl rfl))).lt
  obtain ⟨A,o,f,c,e⟩ := realize R names row t
  exact ⟨A,o,⟨fun x i => f (x,i),fun x y i j => c (x,i) (y,j),fun x y i j => e (x,i) (y,j)⟩⟩

include names in
theorem weight_test (d : TextOrder R H A) (a : Term H Γ (old ∘ x)) (b : Term H Γ (old ∘ y))
    (l : Calc H Γ i) (r : Calc H Γ j) : Def H Γ (fun z => d.weight (x z) (i z) < d.weight (y z) (j z)) := by
  have u := text_test R names (x := x ∘ Prod.fst) (y := y ∘ Prod.fst) (a.fst nat) (b.fst nat)
    (l.fst nat) (r.fst nat) (Eval.number H (a := Prod.snd) (Term.snd H _ _))
  exact (PairTest.first R names (s := fun z => text R H (x z) (i z))
    (t := fun z => text R H (y z) (j z)) u).congr fun _ => (d.cmp ..).symm
end
end R5WKeys
