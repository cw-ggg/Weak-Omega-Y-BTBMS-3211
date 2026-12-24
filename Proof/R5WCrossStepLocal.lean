import R5WCrossStepStage
import R5WGoodPartBare
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WCrossStep.Safe
open R5WFreeze (Keys slots rows init)
open R5WFreeze.Safe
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
variable [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {u : Num V → Old V} (names : BareRun.Named H) (ad : Admissible H u)

variable {a : X → O H} {x r : X → Old V}
theorem child_def (names : BareRun.Named H) (pa : Term H Γ (mark ∘ a)) (pr : Term H Γ (old ∘ r))
    (px : Term H Γ (old ∘ x)) : Def H Γ (fun v => Child R H (a v) (r v) (x v)) := by
  refine exN H ?_
  intro Y Δ π n z t
  refine exN H ?_
  intro Z Θ ρ k y w
  let l := n.trans k
  have e := test_def R names step_pr (z := z ∘ ρ) (k.term t) w
  simp only [R.left_pair,R.right_pair,comp_apply] at e
  refine e.and (((eq_mark (x := a ∘ π ∘ ρ) (y := fun _ => zero H) (l.term pa) (Term.const H (.old (obj H (zero H)).property))).and
    ((eq_old_def (y := numeral H ∘ z ∘ ρ) (l.term pr) (k.term t)).and
      (eq_old_def (y := numeral H ∘ y) (l.term px) w))).or
    ((lt_mark (x := fun _ => zero H) (y := a ∘ π ∘ ρ) (Term.const H (.old (obj H (zero H)).property)) (l.term pa)).and (exOld H ?_)))
  intro W Λ σ u g b
  let m := l.trans u
  exact (load_def R names (x := r ∘ π ∘ ρ ∘ σ) (z := z ∘ ρ ∘ σ) (m.term pr) ((k.trans u).term t) b).and
    (push_def R names (a := a ∘ π ∘ ρ ∘ σ) (r := r ∘ π ∘ ρ ∘ σ) (y := y ∘ σ) (z := z ∘ ρ ∘ σ)
      (x := x ∘ π ∘ ρ ∘ σ) (m.term pa) (m.term pr) (u.term w) b ((k.trans u).term t) (m.term px))

theorem stock : Def H {old} (origin R names ad).stock := by
  refine exOrd ?_
  intro Y Δ π m a t
  refine exOld H ?_
  intro Z Θ ρ v r w
  exact (source R names ad (a := a ∘ ρ) (r := r) (v.term t) w).and
    (child_def R names (a := a ∘ ρ) (r := r) (x := π ∘ ρ) (v.term t) w ((m.trans v).term (.inl rfl)))

variable {K : Type} [LinearOrder K] {k : Keys V K}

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
end R5WCrossStep.Safe
