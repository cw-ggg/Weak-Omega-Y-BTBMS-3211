import R5HighReadbackScript
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 10000
namespace R5HighReadback
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches
open R5WFreeze hiding Child Step push_load zero_load inherit_slots
open R5WCrossStep (Below Valid)
open R5WTerminal (Has Chain Inherit lenAt kid Output markHigh)
noncomputable section
variable {U K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} [LinearOrder K]
  {x y r t f : Old V} {z w i j : Num V} {a b : O H}
  {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V} {A₀ : Raw (Tests V)}
  (M : R5HighRoot.Request R H A d A₀) (keys : Keys V K)


open R5WHistory (Listed Attached Correct Reaches once reply)
variable {q s : Num V} {h : Old V}
theorem path {T : Num V} (pick : (M.slice keys).selected x) (chain : Chain H x t)
    (p : Load R H t q h) (l : Load R H x z f) (step : Below R z w) (down : Below R q w)
    (ok : Correct R T (phys R w)) (read : ∀ i < phys R w, ∀ j, reply R T i = R.S j ↔ Reply R (get R s i) j)
    (atRow : ∀ a, Below R a w → get R s (phys R a) = head R a) :
    Reaches R T (phys R z) (phys R q) := by
  let J := fun y => let v := R5WFreeze.address R H y
                    Below R v w → Reaches R T (phys R v) (phys R q)
  have low : Def V {old} J := by
    refine (address_read R M.names).bind (numbers H) (S := fun y => Below R y.2 w →
      Reaches R T (phys R y.2) (phys R q)) ?_
    have r := Raw.PR.id.left
    have v := Raw.PR.id.right
    have reach := R5WHistory.reaches_pr r.right.left (R5WFreeze.phys_pr.comp v) r.right.right
    have pr := (R5WCrossStep.below_pr.pre (v.pair r.left)).imp reach
    have e := R5WFreeze.test_def R M.names pr (z := fun _ => R.pair w (R.pair T (phys R q)))
      (y := Prod.snd) (Γ := up {old (V := V)} nat) (Term.const _) (Term.snd _ _)
    simpa only [R.left_pair,R.right_pair] using e
  have lt := R5WCrossStep.Below.lt R down
  suffices j : J x by unfold J at j;rw [address_eq R l] at j;exact j step
  refine along M keys low ?_ ?_ pick chain
  · intro _;unfold J;rw [address_eq R p];exact fun _ => (ok _ lt _ lt).mpr (.inl rfl)
  intro b u v r a load st e
  unfold J at e ⊢
  rw [address_eq R load] at e
  rw [address_eq R (R5WCrossStep.push_load R load st)]
  dsimp only
  intro sub
  have k := R5WCrossStep.Below.lt R sub
  refine (ok _ k _ lt).mpr (.inr ⟨_,R5WCrossStep.Below.lt R st.1,?_,e (R5WCrossStep.Below.trans R st.1 sub)⟩)
  rw [read _ k,atRow r sub];exact st.2


open R5WRender (Inspected entire Layout BoundAt originAt)

theorem residual (seenAll : Inspected R d) {k : Num V}
    (v : Valid R z) (lines : ∀ p, p = z ∨ Below R p z → get R s (phys R p) = head R p) (live : Live M keys x) (load : Load R H x z f) (seen : Listed R (d j) (base R z) s)
    (attach : Attached R s (base R z) (word R z) s) (lower : R5WFreeze.start R z ≤ k) :
    R5WRender.Valid R H x (entire R s (phys R z) k) ∧ ∀ j, Layout R z k j (entire R s (phys R z) k) := by
  have l := v.2.1
  have q := seenAll j s z seen attach l k
  have keep : R.zero < k ∨ R.right (get R (head R z) R.zero) ≠ R.zero := by
    by_cases e : R.right (get R (head R z) R.zero) = R.zero
    · rw [R5WFreeze.start,if_pos e] at lower
      exact .inl ((R5WBlocks.next R).mp lower)
    exact .inr e
  refine ⟨?_,fun j => (q j).1⟩
  intro i b h
  obtain ⟨p,_,e,r⟩ := (q R.zero).2 keep i b h
  rw [BoundAt,originAt,address_eq R load,e]
  rcases lt_or_ge p (phys R z) with u|u
  · have hi : phys R z < len R s := by rw [attach.1]; exact R5WBlocks.shift_strict R _ l
    have row := (((M.src.inspect j).layer seen).2 _ hi (base_le R _ _)).1
    obtain ⟨a,w⟩ := (liveStock M keys).prior M.src M.mem live load lines ((M.src.simple j).simple seen hi)
      row.2.1 u le_rfl (r u)
    exact .inr ⟨a,p,rfl,w⟩
  exact .inl ((R5WBlocks.lt_next R).mpr u)

end
end R5HighReadback
