import R5WFreezePriority
import R5WFreezeSelect
import R5WLimitsTrace
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WFreeze.Safe
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark mark_inj)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {n : ℕ} {M : Thin.Model true (n+1) V}
theorem on_def (H : HeadData V) {x y : X → Old V}
    (p : Term H Γ (fun z => (x z).val)) (q : Term H Γ (fun z => (y z).val)) :
    Def H Γ (fun z => Graph.OnDomain (part V) (x z) (y z)) := by
  let σ := fun n (z : X) => if n = 0 then x z else y z
  have obs (n) : Term H Γ (fun z => (σ n z).val) := by
    unfold σ; split_ifs <;> first | exact p | exact q
  exact (Def.head H (Pure.on_matrix 0 1) σ obs).congr fun _ => Graph.onDomain_real 0 1

theorem issued_def {a : X → O H} {g : X → Old V}
    (u : Term H Γ (fun x => mark (a x))) (v : Term H Γ (fun x => (g x).val)) :
    Def H Γ (fun x => Issued H (a x) (g x)) := by
  refine exOrd ?_
  intro Y Δ π m c l
  refine exOrd ?_
  intro Z Θ ρ w z t
  exact (value_def (w.term l) ((m.trans w).term v)).and
    (combine_def (w.term l) t ((m.trans w).term u))

theorem at_def (H : HeadData V) {g r : X → Old V} {j : X → Num V}
    (f : Term H Γ (fun x => (g x).val)) (t : Term H Γ (fun x => (j x).val))
    (u : Term H Γ (fun x => (r x).val)) : Def H Γ (fun x => At H (g x) (j x) (r x)) :=
  entry_old_def (H := H) (x := OldInduction.old H ∘ j) f t u

variable [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {u : Num V → Old V} (names : BareRun.Named H) (ad : Admissible H u)

theorem source {a : X → O H} {r : X → Old V}
    (t : Term H Γ (mark ∘ a)) (w : Term H Γ (old ∘ r)) :
    Def H Γ (fun z => (origin R names ad).source (a z) (r z)) := by
  have o : Term H Γ (fun _ => mark (zero H)) := Term.const H (.old (obj H (zero H)).property)
  refine ((eq_mark (x := a) (y := fun _ => zero H) t o).and ?_).or
    ((lt_mark (x := fun _ => zero H) (y := a) o t).and (exOld H ?_))
  · obtain ⟨g,p⟩ := ad
    change Def H Γ (fun z => ∃ i, u i = r z)
    refine exN H ?_
    intro Y Δ π m i l
    exact (at_def H (g := fun _ => g) (r := r ∘ π) (j := i) (Term.const H (.old g.property)) l
      (m.term w)).congr fun _ => p.2 _ _
  intro Y Δ π m y q
  refine (issued_def (a := a ∘ π) (g := y) (m.term t) q).and
    ((on_def H (x := y) (y := fun _ => NatPlus.wObj H) q (Term.const H (.old H.shared))).and ?_)
  exact (at_def H (g := y ∘ Prod.fst) (j := Prod.snd) (r := r ∘ π ∘ Prod.fst)
    (q.fst nat) (Term.snd H _ _) ((m.term w).fst nat)).ex (numbers H)

theorem stock : Def H {old} (origin R names ad).stock := by
  refine exOrd ?_
  intro Y Δ π m a t
  refine exOld H ?_
  intro Z Θ ρ v r w
  exact (source R names ad (a := a ∘ ρ) (r := r) (v.term t) w).and
    (child_def R names (a := a ∘ ρ) (r := r) (x := π ∘ ρ) (v.term t) w ((m.trans v).term (.inl rfl)))

variable {K : Type} [LinearOrder K] {k : Keys V K}

def LocalKey (H : HeadData V) (k : Keys V K) := Def H (up (up (up {old} nat) old) nat)
  (fun z => k.value z.1.1.1 z.1.1.2 < k.value z.1.2 z.2)

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem key {c : Old V → Num V} (h : LocalKey H k) (e : Calc H {old} c) :
    Def H (up {old} old) (fun z => k.value z.2 (c z.2) < k.value z.1 (c z.1)) := by
  let Δ := up {old (V := V)} (old (V := V))
  have r : Calc H Δ (fun z => c z.2) := e.comp Prod.snd (by rintro _ rfl;exact Term.snd H _ _)
  refine r.bind (numbers H) (S := fun z => k.value z.1.2 z.2 < k.value z.1.1 (c z.1.1)) ?_
  refine ((e.fst old).fst nat).bind (numbers H) (S := fun z => k.value z.1.1.2 z.1.2 < k.value z.1.1.1 z.2) ?_
  apply Def.comp h (fun z : ((Old V × Old V) × Num V) × Num V => (((z.1.1.2,z.1.2),z.1.1.1),z.2))
  rintro _ (rfl|⟨⟨_,rfl|⟨⟨_,rfl|⟨⟨j,hj⟩,rfl⟩⟩,rfl⟩⟩,rfl⟩)
  · exact Term.snd H _ _
  · exact (((show Term H {old} (old (V := V)) from .inl rfl).fst old).fst nat).fst nat
  · exact (Term.snd H _ _).fst _
  obtain rfl : j = old := hj
  exact ((Term.snd H _ _).fst _).fst _

include names in
theorem name {c : Old V → Num V} (e : Calc H {old} c) (a : Label H) :
    Def H {old} (fun z => label R H z (c z) = a) := by
  refine e.bind (numbers H) (S := fun z => label R H z.1 z.2 = a) ?_
  have t : Term H {old} (old (V := V)) := .inl rfl
  cases a using WithBot.recBotCoe with
  | coe a =>
    exact (consult_def R names (u := Prod.fst) (t := Prod.snd) (d := fun _ => a)
      (t.fst _) (Term.snd H _ _) (Term.const H (.old (obj H a).property))).congr fun _ => (label_iff R).symm
  | bot =>
    have f := consult_def R names (u := fun z : (Old V × Num V) × O H => z.1.1)
      (t := fun z => z.1.2) (d := Prod.snd) ((t.fst _).fst _) ((Term.snd H _ _).fst _) (Term.snd H _ _)
    refine (f.ex (marks H)).neg.congr ?_
    intro z
    simp only [← label_iff R]
    cases label R H z.1 z.2 using WithBot.recBotCoe <;> simp

variable {P : R5WChart.Source M.toHeadData n X} {D : Five M.toHeadData (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)}
  {S : Setup C M.toHeadData n K (O M.toHeadData)}
  {names' : BareRun.Named M.toHeadData} {adm : Admissible M.toHeadData u}

/-- Only the cursor and the pre-time key comparison depend on the price
system. The row, log, sources and labels have old tests independently. -/
theorem physical (m : Matches R names' adm B k S)
    (p : OnSquares M (fun x y => S.p.rank x ≤ S.p.rank y)) (q : LocalKey M.toHeadData k)
    (cuts : ∀ e, Calc M.toHeadData {old} (B.cut e)) : R5WLimits.Physical M S := by
  refine ⟨p,?_,?_⟩
  · intro a
    rw [m.table]
    have d := (stock R names' adm).and (name R names' (cuts S.first) a)
    apply square
    exact (d.comp Prod.snd (by rintro _ rfl;exact Term.snd _ _ _)).and (key q (cuts S.first))
  intro e _ a
  rw [m.table]
  apply square
  exact ((name R names' (cuts e) a).comp Prod.snd (by rintro _ rfl;exact Term.snd _ _ _)).and (key q (cuts e))
end
end R5WFreeze.Safe
