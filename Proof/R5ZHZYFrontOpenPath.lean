import R5ZHZYFrontStepAudit
/-! 从 R5WCrossOpenPath 移至单点初切。 -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace R5ZHZYFront.Start
open R5WCrossOpen R5WCrossStep
open OneY.PairPTO.ACA R5WInternal R5WBlocks R5WPool R5WBranches R5WFreeze R5WCrossStep
open R5WHistory (Attached Listed Reaches Correct once Simple Parent)
noncomputable section
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WTerminal (Chain)
variable {U X K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K]
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {x y r t f h : Old V} {z w i j s q : Num V} {a b : O H}
variable (F : Start R names ad keys)

theorem path (pick : F.pick x) (chain : Chain H x t)
    (p : Load R H t q h) (l : Load R H x z f) (step : Below R z w) (down : Below R q w)
    (ok : Correct R (once R s (phys R w)) (phys R w)) (read : Simple R s (phys R w))
    (atRow : ∀ a, Below R a w → get R s (phys R a) = head R a) :
    Reaches R (once R s (phys R w)) (phys R z) (phys R q) := by
  let T := once R s (phys R w)
  let J := fun y => let v := R5WFreeze.address R H y
                    Below R v w → Reaches R T (phys R v) (phys R q)
  have low : Def V {old} J := by
    refine (address_read R names).bind (numbers H) (S := fun y => Below R y.2 w →
      Reaches R T (phys R y.2) (phys R q)) ?_
    have r := Raw.PR.id.left
    have v := Raw.PR.id.right
    have reach := R5WHistory.reaches_pr r.right.left (R5WFreeze.phys_pr.comp v) r.right.right
    have pr := (R5WCrossStep.below_pr.pre (v.pair r.left)).imp reach
    have e := R5WFreeze.test_def R names pr (z := fun _ => R.pair w (R.pair T (phys R q)))
      (y := Prod.snd) (Γ := up {old (V := V)} nat) (Term.const _) (Term.snd _ _)
    simpa only [R.left_pair,R.right_pair] using e
  have lt := Below.lt R down
  suffices j : J x by unfold J at j;rw [address_eq R l] at j;exact j step
  refine F.along low ?_ ?_ pick chain
  · intro _;unfold J;rw [address_eq R p];exact fun _ => (ok _ lt _ lt).mpr (.inl rfl)
  intro b u v r a _ load st e
  unfold J at e ⊢
  rw [address_eq R load] at e
  rw [address_eq R (R5WCrossStep.push_load R load st)]
  dsimp only
  intro sub
  have k := Below.lt R sub
  refine (ok _ k _ lt).mpr (.inr ⟨_,Below.lt R st.1,?_,e (Below.trans R st.1 sub)⟩)
  rw [read.once k.le,rep_iff,atRow r sub];exact st.2
end
end R5ZHZYFront.Start
