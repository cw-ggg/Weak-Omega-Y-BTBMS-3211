import R5ZHZYRouteSight
/-! 把旧名链读作同一实物栈上的可达关系，并抽取裸头与闭列检查。 -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace R5ZHZYScan
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WFreeze R5WBranches R5ZHZYCover R5ZHZYScan.Times
noncomputable section
variable {U I : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {m b : ℕ} {d : Num V → Num V} {u : Num V → Old V}
  [LinearOrder I] {key : Old V → I} {r : Ranking H}
namespace Input
open R5WHistory (Answer Parent Listed reply Attached Reaches)
open R5WChanges (Copy used query OnRoute)
open R5WCrossStep (Below depth)
open R5WReselectSend (Record Bill)
open R5WRender (entire originAt)
variable (X : Input H R d u m b) {W : X.E → Row H} (run : X.Done W)
  {x y f h : Old V} {z w s t v i j k r₀ : Num V}
open R5WCrossStep (Child Step Valid below_pr zero_load push_load inherit_slots)
open R5WTerminal (Has Chain Inherit lenAt kid Output markHigh)
variable {a a₀ : O H} {q t₀ : Old V}
open R5WHistory (Correct)
variable {q : Num V} {t : Old V}
include run in
theorem path {T : Num V} (pick : (W X.startCut).take x) (chain : Chain H x t)
    (p : Load R H t q h) (l : Load R H x z f) (step : Below R z w) (down : Below R q w)
    (ok : Correct R T (phys R w)) (read : ∀ i < phys R w, ∀ j, reply R T i = R.S j ↔ Reply R (get R s i) j)
    (atRow : ∀ a, Below R a w → get R s (phys R a) = head R a) :
    Reaches R T (phys R z) (phys R q) := by
  let J := fun y => let v := R5WFreeze.address R H y
                    Below R v w → Reaches R T (phys R v) (phys R q)
  have low : Def V {old} J := by
    refine (address_read R X.names).bind (numbers H) (S := fun y => Below R y.2 w →
      Reaches R T (phys R y.2) (phys R q)) ?_
    have r := Raw.PR.id.left
    have v := Raw.PR.id.right
    have reach := R5WHistory.reaches_pr r.right.left (R5WFreeze.phys_pr.comp v) r.right.right
    have pr := (R5WCrossStep.below_pr.pre (v.pair r.left)).imp reach
    have e := R5WFreeze.test_def R X.names pr (z := fun _ => R.pair w (R.pair T (phys R q)))
      (y := Prod.snd) (Γ := up {old (V := V)} nat) (Term.const _) (Term.snd _ _)
    simpa only [R.left_pair,R.right_pair] using e
  have lt := R5WCrossStep.Below.lt R down
  suffices j : J x by unfold J at j;rw [address_eq R l] at j;exact j step
  refine X.along run low ?_ ?_ pick chain
  · intro _;unfold J;rw [address_eq R p];exact fun _ => (ok _ lt _ lt).mpr (.inl rfl)
  intro b u v r a _ load st e
  unfold J at e ⊢
  rw [address_eq R load] at e
  rw [address_eq R (R5WCrossStep.push_load R load st)]
  dsimp only
  intro sub
  have k := R5WCrossStep.Below.lt R sub
  refine (ok _ k _ lt).mpr (.inr ⟨_,R5WCrossStep.Below.lt R st.1,?_,e (R5WCrossStep.Below.trans R st.1 sub)⟩)
  rw [read _ k,atRow r sub];exact st.2

variable (ev : Evidence R H d)
include ev in
theorem Evidence.bare (s t i : Num V) : R5WTapes.Bare R s t i := by
  obtain ⟨n,l⟩ := ev.large (R.pair s (R.pair t i))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ok,_⟩ := ev.book.finalCheck n
  have h := ok _ l
  simp only [R.left_pair,R.right_pair] at h
  exact h

include ev in
theorem Evidence.query (i : Num V) : R5WTerminal.BareQuery R (d i) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := ev.book.finalCheck i
  exact h

include ev in
theorem Evidence.closed (src : R5WBranches.Source R decoder d) : R5WCrossClosed.Strict R decoder d := by
  have ok (i) : R5WCrossClosed.Check R decoder (d i) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := R5WTapes.project (ev.book.finalCheck i)
    exact h
  intro z w p q down
  have a := src.atRoot R p
  have c := src.atRoot R q
  obtain ⟨i,e,_⟩ := p
  obtain ⟨n,l⟩ := ev.large (max (ev.clock i) (max z w))
  rw [max_le_iff,max_le_iff] at l
  have f : R5WMixedRows.terminal R 1 (ev.clock i) = d i := (ev.book.finish i).2
  have pos : R.zero < R.left z := ((R5WBlocks.zero_le R _).trans_lt a.closed.1).trans_le
    (((src.marked i).2.1.1 _ (a.bound.trans_eq e)).1.trans a.bound)
  have eq := e.trans f.symm
  exact ok n _ ((R5WBlocks.lt_next R).mpr l.1) (pos.trans_eq eq).ne'
    z ((R5WBlocks.lt_next R).mpr l.2.1) eq a.closed w ((R5WBlocks.lt_next R).mpr l.2.2) down c.closed
end Input
end
end R5ZHZYScan
