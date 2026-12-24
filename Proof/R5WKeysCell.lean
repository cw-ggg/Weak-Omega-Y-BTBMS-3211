import R5WKeysWord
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
variable (names : BareRun.Named H) {x y : X → Old V} {i j : X → Num V}

def parent (H : HeadData V) (x : Old V) (i : Num V) :=
  (R5WFreeze.label R H x i).unbotD (zero H)

def lengthAt (H : HeadData V) (x : Old V) := len R (head R (address R H x))

def cell (H : HeadData V) (height : Old V → Num V → A) (x : Old V) (i : Num V) : Head H A :=
  @ite _ (i < lengthAt R H x) (propDecidable _) (↑(toLex (parent R H x i,height x i))) ⊥

def suffix (H : HeadData V) (height : Old V → Num V → A) (x : Old V) (k i : Num V) :=
  cell R H height x (R5WInternal.add R k i)

include R names in
theorem lt_test (l : Calc H Γ i) (r : Calc H Γ j) : Def H Γ (fun z => i z < j z) :=
  (Eval.num_lt (H := H) l r).congr fun _ => num_order names _ _ R.less

include names in
theorem sum_test (l : Calc H Γ i) (r : Calc H Γ j) :
    Calc H Γ (fun z => R5WInternal.add R (i z) (j z)) := by
  have q : Calc H Γ (fun z => R.pair (i z) (j z)) := by
    refine (l.fst nat).bind (numbers H) (S := fun z => R.pair z.2 (j z.1.1) = z.1.2) ?_
    refine ((r.fst nat).fst nat).bind (numbers H) (S := fun z => R.pair z.1.2 z.2 = z.1.1.2) ?_
    exact Safe.pair_def R names (s := fun z : ((X × Num V) × Num V) × Num V => z.1.2) (t := Prod.snd) (j := fun z : ((X × Num V) × Num V) × Num V => z.1.1.2)
      ((Term.snd H _ _).fst _) (Term.snd H _ _) (((Term.snd H _ _).fst _).fst _)
  obtain ⟨g,e⟩ := run_graph R names (add_pr Raw.PR.id.left Raw.PR.id.right)
  have p : Calc H Γ (fun z => R5WInternal.add R (R.left (R.pair (i z) (j z))) (R.right (R.pair (i z) (j z)))) := by
    refine (q.fst nat).bind (numbers H) (S := fun z => R5WInternal.add R (R.left z.2) (R.right z.2) = z.1.2) ?_
    exact (Def.entry (Term.const H (.old g.property)) (Term.snd H _ _) ((Term.snd H _ _).fst _)).congr
      fun _ => (e _ _).trans eq_comm
  simpa only [R.left_pair,R.right_pair] using p

include names in
theorem parent_test (t : Term H Γ (old ∘ x)) (l : Calc H Γ i) :
    Eval H Γ mark (fun z => parent R H (x z) (i z)) := by
  refine (l.fst mark).bind (numbers H) (S := fun z => parent R H (x z.1.1) z.2 = z.1.2) ?_
  have c := Safe.consult_def R names (u := fun z : (X × O H) × Num V => x z.1.1) (t := Prod.snd) (d := fun z => z.1.2)
    ((t.fst mark).fst nat) (Term.snd H _ _) ((Term.snd H _ _).fst _)
  have d := Safe.consult_def R names (u := fun z : ((X × O H) × Num V) × O H => x z.1.1.1) (t := fun z => z.1.2)
    (d := Prod.snd) (((t.fst mark).fst nat).fst mark) ((Term.snd H _ _).fst _) (Term.snd H _ _)
  have e := Safe.eq_mark (x := fun _ => zero H) (y := fun z : (X × O H) × Num V => z.1.2)
    (Term.const H (.old (obj H (zero H)).property)) ((Term.snd H Γ mark).fst nat)
  refine (c.or ((d.ex (Safe.marks H)).neg.and e)).congr ?_
  intro z
  simp only [← label_iff R,parent]
  cases R5WFreeze.label R H (x z.1.1) z.2 using WithBot.recBotCoe <;> simp [WithBot.unbotD]

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem mark_lt {a b : X → O H} (l : Eval H Γ mark a) (r : Eval H Γ mark b) :
    Def H Γ (fun z => a z < b z) := by
  refine l.bind (Safe.marks H) (S := fun z => z.2 < b z.1) ?_
  exact (r.fst mark).bind (Safe.marks H) (S := fun z => z.1.2 < z.2)
    (Def.mem ((Term.snd H _ _).fst mark) (Term.snd H _ _))

structure Parts (H : HeadData V) (A B : Type) [LinearOrder A] [LinearOrder B] where
  height : Old V → Num V → A
  body : Old V → B
  height_lt : ∀ {Y : Type} {Δ : Set (Y → U)} {r s : Y → Old V} {a b : Y → Num V},
    Term H Δ (old ∘ r) → Term H Δ (old ∘ s) → Calc H Δ a → Calc H Δ b →
    Def H Δ (fun z => height (r z) (a z) < height (s z) (b z))
  body_lt : ∀ {Y : Type} {Δ : Set (Y → U)} {r s : Y → Old V},
    Term H Δ (old ∘ r) → Term H Δ (old ∘ s) → Def H Δ (fun z => body (r z) < body (s z))

end
end R5WKeys
