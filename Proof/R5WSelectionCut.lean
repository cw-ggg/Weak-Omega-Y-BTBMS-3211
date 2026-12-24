import R5WFreezePrices

/-! 按原物理行查询任一固定阈词。只取最长连续通过的前缀，
不假设落选记录所有前缀的归约字递增。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WSelection
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WInternal R5WChanges R5WPrices R5WFreeze
open HeadClock R5WRegister R5WDescent R5WChoose R5WLogic
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A C : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {n : ℕ} (D : R5WCode.Decoder n) (names : BareRun.Named H)
  [LinearOrder A] [LinearOrder C] (P : R5WKeys.Parts H A C)
  {x y : X → Old V} {i j : X → Num V}

def text (x : Old V) (i : Num V) := normal R D H P.height x (R.S i)

def pass (x : Old V) (i : Num V) (v : Num V → WithBot A) (b : Bool) :=
  smallLt H i (clear R names x) ∨ (rows R names).active x i ∧
    (Diff (text R D P x i) v ∨ text R D P x i = v ∧ b = true)

theorem pass_def (a : Term H Γ (old ∘ x)) (c : Term H Γ (nat ∘ i))
    (f : Term H Γ (old ∘ y)) (g : Term H Γ (nat ∘ j)) (b : Bool) :
    Def H Γ (fun z => pass R D names P (x z) (i z) (text R D P (y z) (j z)) b) := by
  have l : Calc H Γ (fun z => R.S (i z)) := R5WKeys.apply_test R names Raw.PR.id.succ
    (Eval.number H (a := i) c)
  have r : Calc H Γ (fun z => R.S (j z)) := R5WKeys.apply_test R names Raw.PR.id.succ
    (Eval.number H (a := j) g)
  have words := Safe.letters R D names P (x := x ∘ Prod.fst) (y := y ∘ Prod.fst)
    (a.fst nat) (f.fst nat) (l.fst nat) (r.fst nat) (Eval.number H (a := Prod.snd) (Term.snd H _ _))
  let s := fun z => text R D P (x z) (i z)
  let t := fun z => text R D P (y z) (j z)
  have lt := R5WKeys.PairTest.first R names (s := s) (t := t) words
  have eq := R5WKeys.PairTest.all_eq H (s := s) (t := t) words
  have w : Map H Γ (up {old} nat) (fun z => (x z,i z)) := by
    rintro _ (rfl|⟨⟨j,h⟩,rfl⟩)
    · exact c
    obtain rfl : j = old := h
    exact a
  exact ((Safe.below (Safe.clear_read R names)).comp _ w).or
    (((Safe.active R names).comp _ w).and (lt.or (eq.and (Def.constProp H (b = true)))))

def Stop (x : Old V) (v : Num V → WithBot A) (b : Bool) (i : Num V) :=
  ¬ pass R D names P x i v b ∧ ∀ j, smallLt H j i → pass R D names P x j v b

theorem stop_exists (x y : Old V) (j : Num V) (b : Bool) :
    ∃ i, Stop R D names P x (text R D P y j) b i := by
  have q := pass_def R D names P (Γ := {nat}) (x := fun _ => x) (y := fun _ => y)
    (j := fun _ => j) (i := id) (Term.const H (.old x.property)) (.inl rfl)
    (Term.const H (.old y.property)) (Term.const H (.old (OldInduction.old H j).property)) b
  let B := R5WFreeze.rows R names
  letI := numOrder H
  obtain ⟨k,m,p⟩ := leastNum H q.forget.neg ⟨B.len x,fun l => l.elim
    (fun s => (B.le x).not_gt s) (fun s => s.1.2.false)⟩
  exact ⟨k,m,fun _ l => not_not.mp (p _ l)⟩

def cursor (x y : Old V) (j : Num V) (b : Bool) := (stop_exists R D names P x y j b).choose

theorem cursor_iff (x y : Old V) (i j : Num V) (b : Bool) :
    Stop R D names P x (text R D P y j) b i ↔ cursor R D names P x y j b = i := by
  have h := (stop_exists R D names P x y j b).choose_spec
  letI := numOrder H
  exact ⟨fun q => le_antisymm (le_of_not_gt fun l => q.1 (h.2 _ l))
    (le_of_not_gt fun l => h.1 (q.2 _ l)),by rintro rfl;exact h⟩

theorem cursor_def (a : Term H Γ (old ∘ x)) (f : Term H Γ (old ∘ y))
    (g : Term H Γ (nat ∘ j)) (b : Bool) :
    Calc H Γ (fun z => cursor R D names P (x z) (y z) (j z) b) := by
  have q := pass_def R D names P (x := x ∘ Prod.fst) (i := Prod.snd) (y := y ∘ Prod.fst)
    (j := j ∘ Prod.fst) (a.fst nat) (Term.snd H _ _) (f.fst nat) (g.fst nat) b
  have r := pass_def (Γ := up (up Γ (nat (V := V))) nat) R D names P (x := x ∘ Prod.fst ∘ Prod.fst) (i := Prod.snd)
    (y := y ∘ Prod.fst ∘ Prod.fst) (j := j ∘ Prod.fst ∘ Prod.fst)
    ((a.fst nat).fst nat) (Term.snd H _ _) ((f.fst nat).fst nat) ((g.fst nat).fst nat) b
  have e : Def H (up (up Γ (nat (V := V))) (nat (V := V))) (fun z => smallLt H z.2 z.1.2) :=
    Def.mem (Term.snd H _ _) ((Term.snd H _ _).fst _)
  exact (q.neg.and ((e.imp r).all (numbers H))).congr fun _ => cursor_iff R D names P _ _ _ _ b
end
end R5WSelection
