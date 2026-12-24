import R5WKeysCell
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
variable (names : BareRun.Named H) (d : Parts H A B) {x y : X → Old V} {i j : X → Num V}

include names in
theorem cell_test (t : Term H Γ (old ∘ x)) (v : Term H Γ (old ∘ y)) (l : Calc H Γ i) (r : Calc H Γ j) :
    PairTest H Γ (fun z => cell R H d.height (x z) (i z)) (fun z => cell R H d.height (y z) (j z)) := by
  have p := parent_test R names (x := x) t l
  have q := parent_test R names (x := y) v r
  have g : PairTest H Γ (fun z => parent R H (x z) (i z)) (fun z => parent R H (y z) (j z)) :=
    ⟨mark_lt p q, mark_lt q p⟩
  have h : PairTest H Γ (fun z => d.height (x z) (i z)) (fun z => d.height (y z) (j z)) :=
    ⟨d.height_lt t v l r,d.height_lt v t r l⟩
  have a : Calc H Γ (lengthAt R H ∘ x) := (Safe.column_read R names (len_pr (get_pr loc_pr.left.left loc_pr.right))).comp x (by rintro _ rfl; exact t)
  have b : Calc H Γ (lengthAt R H ∘ y) := (Safe.column_read R names (len_pr (get_pr loc_pr.left.left loc_pr.right))).comp y (by rintro _ rfl; exact v)
  unfold cell
  exact (g.lex h).pad (lt_test R names l a) (lt_test R names r b)

include names in
theorem before_test (t : Term H Γ (old ∘ x)) (v : Term H Γ (old ∘ y)) (l : Calc H Γ i) (r : Calc H Γ j) :
    Def H Γ (fun z => Before (suffix R H d.height (x z) (i z)) (suffix R H d.height (y z) (j z))
      (d.body (x z)) (d.body (y z))) := by
  let f := fun z => suffix R H d.height (x z) (i z)
  let g := fun z => suffix R H d.height (y z) (j z)
  have u : Calc H (up Γ nat) (Prod.snd : X × Num V → Num V) := Eval.number H (Term.snd H _ _)
  have a := cell_test R names d (x := x ∘ Prod.fst) (y := y ∘ Prod.fst) (t.fst nat) (v.fst nat)
    (sum_test R names (l.fst nat) u) (sum_test R names (r.fst nat) u)
  exact (PairTest.first R names (s := f) (t := g) a).or
    ((PairTest.all_eq H (s := f) (t := g) a).and (d.body_lt t v))

structure Reads {K : Type} [LinearOrder K] (k : Keys V K) : Prop where
  compare : ∀ x y i j, k.value x i < k.value y j ↔
    Before (suffix R H d.height x i) (suffix R H d.height y j) (d.body x) (d.body y)

include names in
theorem build : ∃ (K : Type) (_ : LinearOrder K) (k : Keys V K), Reads R d k := by
  let row := fun z : Old V × Num V => suffix R H d.height z.1 z.2
  have sm (x y : Old V × Num V) : Def H {nat} (fun i => row x i < row y i) := by
    have u : Calc H {nat} (id : Num V → Num V) := Eval.number H (.inl rfl)
    exact (cell_test R names d (x := fun _ => x.1) (y := fun _ => y.1) (Term.const H (.old x.1.property)) (Term.const H (.old y.1.property))
      (sum_test R names (Eval.constant H x.2) u) (sum_test R names (Eval.constant H y.2) u)).lt
  obtain ⟨K,o,f,a,b⟩ := realize R names row sm
  let key := fun x i => toLex (f (x,i),d.body x)
  have cmp (x y i j) : key x i < key y j ↔ Before (row (x,i)) (row (y,j)) (d.body x) (d.body y) := by
    simp only [key,Prod.Lex.lt_iff,ofLex_toLex,a,b,Before]
  refine ⟨K ×ₗ B,inferInstance,⟨key,?_⟩,⟨cmp⟩⟩
  have x : Term H {old} (old (V := V)) := .inl rfl
  let Z := ((Old V × Num V) × Old V) × Num V
  apply Def.forget
  refine (before_test R names d (x := fun z : Z => z.1.1.1) (y := fun z => z.1.2)
    (i := fun z => z.1.1.2) (j := Prod.snd) (((x.fst nat).fst old).fst nat) ((Term.snd H _ _).fst _)
    (Eval.number H (((Term.snd H _ _).fst _).fst _)) (Eval.number H (Term.snd H _ _))).congr ?_
  exact fun _ => (cmp ..).symm
end
end R5WKeys
