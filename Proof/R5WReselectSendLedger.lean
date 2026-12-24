import R5WCrossStepAudit
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WReselectSend
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze
noncomputable section
variable {U X Y K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V)) {Γ : Set (Y → U)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y r : Old V} {z w i j : Num V} {a b : O H}
open R5WChanges (Live present Copy Ticket Ledger copy_def phys_def used lookup here)
open R5WCrossStep (Below below_pr)
def Record (H : HeadData V) (x : Old V) (z i : Num V) (y : Old V) := ∃ w f,
  Load R H y w f ∧ Below R w z ∧ phys R w = i ∧ Copy R H x y i
theorem record_def (names₀ : BareRun.Named H) (x : Old V) (z : Num V) : Def V (up {nat} old) (fun v => Record R H x z v.1 v.2) := by
  have t : Term {nat} (nat (V := V)) := .inl rfl
  refine exN H ?_
  intro Z Δ π m w d
  refine exOld H ?_
  intro W Θ ρ o f e
  have a := (m.trans o).term (t.fst old)
  have b := (m.trans o).term (Term.snd {nat} (old (V := V)))
  have down := R5WFreeze.test_def R names₀ below_pr (z := w ∘ ρ) (y := fun _ => z) (o.term d) (Term.const _)
  simp only [R.left_pair,R.right_pair] at down
  exact (load_def R names₀ (x := Prod.snd ∘ π ∘ ρ) (z := w ∘ ρ) b (o.term d) e).and
    (down.and
      ((phys_def R names₀ (s := w ∘ ρ) (t := Prod.fst ∘ π ∘ ρ) (o.term d) a).and
        (copy_def R names₀ x (q := Prod.snd ∘ π ∘ ρ) (t := Prod.fst ∘ π ∘ ρ) b a)))

variable {R} (ma : R5WCrossStep.Matches R names ad B keys F) (ph : R5WFreeze.Physical R B) (run : F.run g)
include ma ph run

/-- 从同一首切中保留目标槽且此前日志一致的最短记录读出该槽的签发母。 -/
theorem locate (pick : F.picked (view V g) F.first x) {f : Old V} (l : Load R H x z f)
    (slot : Slot R H x i a) (pos : zero H < a) : ∃ r, Record R H x z i r ∧ Ticket H a r := by
  let J := fun y => (R5WFreeze.address R H y = z ∨ Below R (R5WFreeze.address R H y) z) ∧
    Slot R H y i a ∧ Copy R H x y i
  have read : Def V {old} J := by
    have t : Term {old} (old (V := V)) := .inl rfl
    refine Def.and ?_ ((slot_def R names (x := id) (i := fun _ => i) (a := fun _ => a) t (Term.const _)
      (Term.const _)).and (copy_def R names x (q := id) (t := fun _ => i) t (Term.const _)))
    refine (address_read R names).bind (numbers H) (S := fun y => y.2 = z ∨ Below R y.2 z) ?_
    have e := R5WFreeze.test_def R names ((Raw.PR.id.left.eq Raw.PR.id.right).or below_pr)
      (z := Prod.snd) (y := fun _ => z) (Γ := up {old (V := V)} nat) (Term.snd _ _) (Term.const _)
    simpa only [R.left_pair,R.right_pair] using e
  obtain ⟨y,w,h,ly,load,⟨eq,hit,cp⟩,mn⟩ := R5WCrossStep.shortest R (present run pick) l read
    ⟨.inl (address_eq R l),slot,fun _ _ _ => Iff.rfl⟩
  rw [address_eq R load] at eq
  obtain ⟨b,s,hq,p,q,step,c⟩ := R5WCrossStep.readLive ma ph ly
  rcases c with ⟨rfl,_,rfl⟩|⟨hi,t,sl,rfl⟩
  · exact (pos.ne' (one_entry.mp ((Load.slot R (R5WCrossStep.zero_load R step)).mp hit)).2).elim
  have old := (R5WCrossStep.origin R names ad).chosen F run hi hq
  obtain ⟨_,u,pay,_,k,entry⟩ := hq.1.resolve_left fun v => hi.ne' v.1
  obtain rfl := (Load.unique R (R5WCrossStep.push_load R sl step) load).1
  have down : Below R p z := eq.elim (fun e => e ▸ step.1) (Below.trans R step.1)
  have prev (j) (e : j < phys R p) (c) : Slot R H s j c ↔
      Slot R H (pack H b s q (put H t (phys R p) b)) j c := by
    rw [R5WCrossStep.inherit_slots R sl step,or_iff_left]; exact fun w => e.ne w.1
  rcases (R5WCrossStep.inherit_slots R sl step).mp hit with inherited|⟨rfl,rfl⟩
  · have lt := (sl.1 _ _ ((Load.slot R sl).mp inherited)).1
    exact (mn _ _ _ (present run old.1) sl ⟨.inr (by rw [address_eq R sl];exact down),inherited,
      fun j h b => (prev _ (h.trans lt) b).trans (cp j h b)⟩ (Below.lt R step.1)).elim
  exact ⟨s,⟨_,_,sl,down,rfl,fun j h b => (prev _ h b).trans (cp j h b)⟩,u,pay,k,entry⟩

def ledger (pick : F.picked (view V g) F.first x) {f : Old V} (l : Load R H x z f) : Ledger R H where
  rel := Record R H x z
  read := record_def R names _ _
  name := lookup R H x
  used := used R H x
  strict := R5WCrossStep.ordered ma ph run pick
  ticket := by
    rintro i b pos (zero|⟨a,j,eq,h⟩) name
    · rw [zero,R5WChanges.none] at name;exact (WithBot.bot_ne_coe name).elim
    obtain rfl := R.succ_injective eq
    obtain rfl := WithBot.coe_eq_coe.mp ((here R h).symm.trans name)
    exact locate ma ph run pick l h pos
end
end R5WReselectSend
