import R5WCrossJoinSplit
import R5WCrossOpenRead
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5WCrossJoin
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WPool R5WBranches R5WFreeze R5WJoin R5WTerminal
open R5WHistory (Extra)
open R5WCrossStep (Below Valid depth)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {Q : Extra n}
  {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) {x y t f h : Old V} {z w i j p q : Num V}
local notation "H₀" => M.toHeadData
local notation "ma" => R5WKeys.bareMatch R X.names X.ad X.k X.p X.h X.F X.adm
local notation "ph" => R5WKeys.barePhysical R X.names
local notation "run₀" => And.left (Classical.choose_spec (execute M X.pre))
open BoundedDef HullTriangle
open R5WHistory (Reaches once Correct Simple Parent)
open R5WCrossOpen (prior_site line rows point_eq applies)
open R5WBlocks (shift_strict lt_next)

theorem chain_path {s : Num V} (pick : oldPick X x) (chain : Chain H₀ x t)
    (p : Load R H₀ t q h) (l : Load R H₀ x z f) (step : Below R z w) (down : Below R q w)
    (ok : Correct R (once R s (phys R w)) (phys R w)) (read : Simple R s (phys R w))
    (atRow : ∀ a, Below R a w → get R s (phys R a) = head R a) :
    Reaches R (once R s (phys R w)) (phys R z) (phys R q) := by
  let T := once R s (phys R w)
  let J := fun y => let v := R5WFreeze.address R H₀ y
                    Below R v w → Reaches R T (phys R v) (phys R q)
  have low : Def V {old} J := by
    refine (address_read R X.names).bind (numbers H₀) (S := fun y => Below R y.2 w →
      Reaches R T (phys R y.2) (phys R q)) ?_
    have r := Raw.PR.id.left
    have v := Raw.PR.id.right
    have reach := R5WHistory.reaches_pr r.right.left (R5WFreeze.phys_pr.comp v) r.right.right
    have pr := (R5WCrossStep.below_pr.pre (v.pair r.left)).imp reach
    have e := R5WFreeze.test_def R X.names pr (z := fun _ => R.pair w (R.pair T (phys R q)))
      (y := Prod.snd) (Γ := up {old (V := V)} nat) (Term.const _) (Term.snd _ _)
    simpa only [R.left_pair,R.right_pair] using e
  have lt := Below.lt R down
  suffices j : J x by unfold J at j;rw [address_eq R l] at j;exact j step
  refine R5WTerminal.along ma ph run₀ low ?_ ?_ pick chain
  · intro _;unfold J;rw [address_eq R p];exact fun _ => (ok _ lt _ lt).mpr (.inl rfl)
  intro b u v r a sel load st e
  have val := (physical X sel load).1
  obtain ⟨_,_,j,_,_,eq⟩ := R5WLetterPay.source X sel load
  have chk : R5WHistory.Inspect R (R.left v) := eq.symm ▸ X.src.inspect j
  obtain ⟨u,ls,att,_⟩ := R5WCrossStep.visible R chk val
  have nxt := R5WCrossStep.lift_step R val ⟨u,ls,att⟩ chk (eq.symm ▸ X.src.simple j) st
  unfold J at e ⊢
  rw [address_eq R load] at e
  rw [address_eq R (push_load R load st)]
  dsimp only
  intro sub
  have k := Below.lt R sub
  refine (ok _ k _ lt).mpr (.inr ⟨_,Below.lt R nxt.1,?_,e (Below.trans R nxt.1 sub)⟩)
  rw [read.once k.le,rep_iff,atRow r sub];exact nxt.2

theorem ceiling (pick : oldPick X x) : ∃ a : O H₀, R5WTerminal.Under R H₀ x a := by
  have live := R5WChanges.present run₀ pick
  obtain ⟨b,r,_,v,w,step,t⟩ := R5WTerminal.readLive ma ph live
  refine ⟨HeadClock.next H₀ b,?_⟩
  intro i a h
  apply (HeadClock.lt_next_iff H₀ _ _).mpr
  rcases t with ⟨rfl,_,rfl⟩|⟨_,_,l,rfl⟩
  · exact (R5WFreeze.one_entry.mp ((R5WFreeze.Load.slot R (R5WFreeze.zero_load R step)).mp h)).2.le
  have load := R5WFreeze.push_load R (a := b) l step
  rcases R5WFreeze.put_entry.mp ((R5WFreeze.Load.slot R load).mp h) with e|e
  · have here := (R5WFreeze.Load.slot R load).mpr (R5WFreeze.put_entry.mpr (.inr ⟨rfl,rfl⟩))
    exact ((R5WChanges.locate ma ph run₀ live load here).1 i (l.1 _ _ e).1 a h).le
  exact e.2.le


theorem old_paid {l : Num V} (fall : R5WSlotsReview.Fall X)
    (tested : ∀ i, R5WCrossOpen.Check R D (X.d i)) (pick : oldPick X x) (chain : Chain H₀ x t)
    (ld : Load R H₀ t q h) (load : Load R H₀ x z f) (step : Below R z w) (down : Below R q w)
    (high : phys R z < R5WBranches.base R w) (par : Parent R (head R w) R.zero (phys R z))
    (reply : Reply R (head R w) p) (lo : p < phys R z) (low : p < phys R q)
    (table : ∀ i ≤ phys R w, get R l i = i) :
    R5WRebase.PaidLT R D (loc R w) l (loc R q) l (R.S (phys R w)) := by
  obtain ⟨bare,second⟩ := reply.resolve_right (fun u => lo.ne (first_eq R u.2 par))
  obtain ⟨_,_,a,_,_,eq⟩ := R5WLetterPay.source X pick load
  have source := step.2.2.1.symm.trans eq
  obtain ⟨v,wlk,agree,u,b⟩ := Valid.walk R down.2.1
  have inspect := X.src.inspect a
  obtain ⟨s,ls,att,fl⟩ := R5WCrossStep.stack R (source.symm ▸ inspect) wlk
  have att' := att
  rw [← u,← b] at att'
  rw [source,← b] at ls
  have bound : phys R w < len R s := by rw [att'.1];exact shift_strict R _ down.2.1.2.1
  have simple := (X.src.simple a).simple ls bound
  have ok := ((inspect.layer ls).2 _ bound (base_le R _ _)).1.2.1
  have path' := chain_path X pick chain ld load step down ok simple (fun _ => rows R wlk agree att' fl)
  have early := prefix_below X pick chain ld load
  have lt : phys R q < R5WBranches.base R w := early.elim (fun e => e.symm ▸ high)
    (fun a => (Below.lt R a).trans high)
  have deep := down.2.2.2.resolve_left fun flat => lt.not_ge (flat.1.2.2.2 ▸ base_le R _ _)
  obtain ⟨gate',y,e⟩ := prior_site R wlk agree down deep
  have left := point_eq R (v := v) u b
  have right := point_eq R (v := v) y e
  rw [source] at wlk
  have a := applies (names := X.names) X.src X.history X.old fall tested (i := depth R q) (j := col R w) (r := col R q)
    (l := phys R z) (p := p) s l wlk fl att deep.1 gate'
  rw [← show word R w = line R v (depth R w) from u,left.1,right.1,left.2,right.2] at a
  exact a down.2.1.2.1 par second bare low path' (fun i h => table _ h.le)
end
end R5WCrossJoin
