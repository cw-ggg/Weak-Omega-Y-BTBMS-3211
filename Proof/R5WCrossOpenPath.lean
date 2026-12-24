import R5WCrossOpenCheck
import R5WCrossStepAudit
/-! 选中前缀的实际回复路径与同栈的跨层地址。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WCrossOpen
open OneY.PairPTO.ACA R5WInternal R5WBlocks R5WPool R5WBranches R5WFreeze R5WCrossStep
open R5WHistory (Attached Listed Reaches Correct once Simple Parent)
noncomputable section
section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {z w v i s : N}

theorem prior_site (p : Walk R (R.left w) v (depth R w))
    (agree : ∀ i < depth R w, tick R w i = node R v i)
    (down : Below R z w) (d : Deep R z w) :
    col R z ≤ gate R v (depth R z) ∧ word R z = line R v (depth R z) ∧
      R5WBranches.base R z = level R v (depth R z) := by
  obtain ⟨b,q,pre,wordEq,lev⟩ := Valid.walk R down.1
  have common (i) (l : i < depth R z) : node R b i = node R v i :=
    (pre _ l).symm.trans ((d.2.1 _ l).trans (agree _ (l.trans d.1)))
  have l := d.2.2.1.1
  rw [agree _ d.1] at l
  refine ⟨l,?_,lev.trans (level_eq R common)⟩
  rw [wordEq,line]
  rcases R.cases_num (depth R z) with h|⟨j,h⟩
  · rw [h,q.1,p.1,down.2.2.1]
  have lt : j < depth R z := by rw [h,lt_next]
  have e := (q.2 j lt).2.2
  rw [h,e,common _ lt];exact (p.2 _ (lt.trans d.1)).2.2.symm

theorem point_eq (u : word R z = line R v i) (b : R5WBranches.base R z = level R v i) :
    point R v i (col R z) = loc R z ∧ numAt R v i (col R z) = phys R z := by
  rw [point,numAt,← u,← b]
  exact ⟨by rw [word,R5WBranches.base,layer,bottom,site,col,R.pair_unpair,R.pair_unpair],rfl⟩

theorem rows (p : Walk R (R.left w) v (depth R w))
    (agree : ∀ i < depth R w, tick R w i = node R v i)
    (att : Attached R s (R5WBranches.base R w) (word R w) s)
    (fl : Follows R s v (depth R w)) (down : Below R z w) :
    get R s (phys R z) = R5WFreeze.row R z := by
  change get R s (add R (R5WBranches.base R z) (col R z)) = get R (word R z) (col R z)
  rcases down.2.2.2 with ⟨f,_⟩|d
  · rw [f.2.2.1,f.2.2.2];exact att.2.2 _ (f.2.2.1 ▸ down.1.2.1)
  obtain ⟨b,u,t⟩ := prior_site R p agree down d
  rw [t,u];exact (fl _ d.1 _ ((lt_next R).mpr b)).2
end

open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WTerminal (Chain)
variable {U X K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y r t f h : Old V} {z w i j s q : Num V} {a b : O H}
variable (m : R5WCrossStep.Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
include m first run

theorem path (pick : F.picked (view V g) F.first x) (chain : Chain H x t)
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
  refine R5WCrossStep.along m first run low ?_ ?_ pick chain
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
end R5WCrossOpen
