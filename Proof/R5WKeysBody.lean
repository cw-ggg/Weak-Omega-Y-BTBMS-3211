import R5WKeysTape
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
variable (names : BareRun.Named H) (d : TextOrder R H A) {x y : X → Old V} {i j : X → Num V}

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (M : RawModel W)

def rise (z i : N) := expr M (M.right (get M (row M z) i))
def sheet (z i : N) := column M (R5WBlocks.colAt M (R5WPool.raw M (loc M z)) i)
def has (z i : N) := M.zero < i ∧ R5WPool.present M (loc M z) i

variable {f g : Raw.Func}

theorem rise_pr (p : Raw.PR f) (q : Raw.PR g) : Raw.PR (fun A a => rise A (f A a) (g A a)) := by
  have t := loc_pr.comp p
  exact (show Raw.PR expr from compute_pr _ _).comp (get_pr (get_pr t.left.left t.right) q).right

theorem sheet_pr (p : Raw.PR f) (q : Raw.PR g) : Raw.PR (fun A a => sheet A (f A a) (g A a)) := by
  have t := loc_pr.comp p
  exact (show Raw.PR column from compute_pr _ _).comp (R5WBlocks.col_pr (t.left.left.pair t.right) q)

theorem has_pr (p : Raw.PR f) (q : Raw.PR g) : Raw.PRPred (fun A a => has A (f A a) (g A a)) :=
  (Raw.PR.zero.lt q).and (present_pr (loc_pr.comp p) q)
end

def height (x : Old V) (i : Num V) := d.weight x (rise R (address R H x) i)

def bodyRow (x : Old V) (i : Num V) : WithBot A :=
  if has R (address R H x) i then ↑(d.weight x (sheet R (address R H x) i)) else ⊥

include names in
theorem addr_test (a : Term H Γ (old ∘ x)) : Calc H Γ (fun z => address R H (x z)) :=
  (Safe.address_read R names).comp x (by rintro _ rfl; exact a)

include names in
theorem sheet_test (a : Term H Γ (old ∘ x)) (l : Calc H Γ i) :
    Calc H Γ (fun z => sheet R (address R H (x z)) (i z)) := by
  have p := apply_test R names (sheet_pr Raw.PR.id.left Raw.PR.id.right)
    (pair_test R names (addr_test R names a) l)
  simpa only [R.left_pair,R.right_pair] using p

include names in
theorem rise_test (a : Term H Γ (old ∘ x)) (l : Calc H Γ i) :
    Calc H Γ (fun z => rise R (address R H (x z)) (i z)) := by
  have p := apply_test R names (rise_pr Raw.PR.id.left Raw.PR.id.right)
    (pair_test R names (addr_test R names a) l)
  simpa only [R.left_pair,R.right_pair] using p

include names in
theorem has_test (a : Term H Γ (old ∘ x)) (l : Calc H Γ i) :
    Def H Γ (fun z => has R (address R H (x z)) (i z)) := by
  refine (addr_test R names a).bind (numbers H) (S := fun z => has R z.2 (i z.1)) ?_
  refine (l.fst nat).bind (numbers H) (S := fun z => has R z.1.2 z.2) ?_
  have p := Safe.test_def R names (has_pr Raw.PR.id.left Raw.PR.id.right)
    (z := fun z : (X × Num V) × Num V => z.1.2) (y := Prod.snd)
    ((Term.snd H Γ nat).fst nat) (Term.snd H _ _)
  simpa only [R.left_pair,R.right_pair] using p

include names in
theorem body_test (a : Term H Γ (old ∘ x)) (b : Term H Γ (old ∘ y)) (l : Calc H Γ i) :
    PairTest H Γ (fun z => bodyRow R d (x z) (i z)) (fun z => bodyRow R d (y z) (i z)) := by
  have p := sheet_test R names a l
  have q := sheet_test R names b l
  exact PairTest.pad ⟨weight_test R names d a b p q,weight_test R names d b a q p⟩
    (has_test R names a l) (has_test R names b l)

structure Complete (parts : Parts H A B) : Prop where
  top : parts.height = height R d
  below : ∀ x y, parts.body x < parts.body y ↔ Diff (bodyRow R d x) (bodyRow R d y)
  eq : ∀ x y, parts.body x = parts.body y ↔ bodyRow R d x = bodyRow R d y

include names in
theorem parts : ∃ (B : Type) (_ : LinearOrder B) (p : Parts H A B), Complete R d p := by
  have sm (x y : Old V) : Def H {nat} (fun i => bodyRow R d x i < bodyRow R d y i) :=
    (body_test R names d (Γ := {nat}) (x := fun _ => x) (y := fun _ => y)
      (Term.const H (.old x.property)) (Term.const H (.old y.property)) (Eval.number H (a := id) (.inl rfl))).lt
  obtain ⟨B,o,f,cmp,eq⟩ := realize R names (bodyRow R d) sm
  refine ⟨B,o,⟨height R d,f,?_,?_⟩,⟨rfl,cmp,eq⟩⟩
  · intro Y Δ r s a b u v i j
    exact weight_test R names d u v (rise_test R names u i) (rise_test R names v j)
  intro Y Δ r s u v
  have e := body_test R names d (x := r ∘ Prod.fst) (y := s ∘ Prod.fst) (u.fst nat) (v.fst nat)
    (Eval.number H (a := Prod.snd) (Term.snd H _ _))
  exact (PairTest.first R names (s := bodyRow R d ∘ r) (t := bodyRow R d ∘ s) e).congr fun _ => (cmp ..).symm
end
end R5WKeys
