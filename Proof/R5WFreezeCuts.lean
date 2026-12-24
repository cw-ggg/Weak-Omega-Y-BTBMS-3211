import R5WFreezeSquares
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
open R5WChart (Scan Event Groups Rows bareDue)

/-- Comparing an arbitrary fixed time to bare consumption reduces to a
single internal initial segment, even when its length is nonstandard. -/
theorem bare_time {P : R5WChart.Source H n X} (D : Five H (n+2)) (e : Event P) :
    Def H {nat} (fun i => bareDue P i ≤ e) := by
  letI := numOrder H
  let C := R5WChart.events P D
  have old : BoundedDef.Def V {nat} (fun i => bareDue P i ≤ e) := by
    have t := R5WChart.bare_read P D (i := Prod.fst) (e := Prod.snd)
      ((show BoundedDef.Term {nat} (nat (V := V)) from .inl rfl).fst C.code) (BoundedDef.Term.snd _ _)
    have l : BoundedDef.Def V (up {nat (V := V)} C.code) (fun z => z.2 ≤ e) :=
      (BoundedDef.Def.mem (BoundedDef.Term.const (C.code e)) (BoundedDef.Term.snd _ _)).neg.congr
        fun z => (not_congr (R5WChart.stamped P D e z.2)).trans not_lt
    exact ((t.and l).ex C.cover).congr fun _ => by simp
  by_cases no : ∃ i, ¬bareDue P i ≤ e
  · obtain ⟨j,g,q⟩ := leastNum H old.neg no
    have l : Def H {nat} (fun i => i < j) := Def.mem (.inl rfl) (Term.const H (.old (numeral H j).property))
    exact l.congr fun i => ⟨fun a => not_not.mp (q i a),fun a => lt_of_not_ge fun b =>
      g (((R5WChart.bare_strict P).monotone b).trans a)⟩
  exact (Def.constProp H True).congr fun i => iff_of_true trivial (not_not.mp fun l => no ⟨i,l⟩)

variable [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V)) (names : BareRun.Named H)
include names in
theorem bare_def {r : X → Old V} {j : X → Num V} (a : Term H Γ (old ∘ r)) (b : Term H Γ (nat ∘ j)) :
    Def H Γ (fun v => bareSlot R H (r v) (j v)) := by
  have c := (address_read R names).comp (Θ := Γ) r (by rintro _ rfl; exact a)
  refine c.bind (numbers H) (S := fun v => j v.1 < len R (head R v.2) ∧
    R.right (get R (head R v.2) (j v.1)) = R.zero) ?_
  have z := loc_pr.comp Raw.PR.id.left
  have y := get_pr z.left.left z.right
  have e := test_def R names ((Raw.PR.id.right.lt (len_pr y)).and ((get_pr y Raw.PR.id.right).right.eq Raw.PR.zero))
    (z := Prod.snd) (y := j ∘ Prod.fst) (Term.snd H Γ nat) (b.fst nat)
  simp only [R.left_pair,R.right_pair,comp_apply] at e
  exact e

theorem clear_read : Calc H {old} (clear R names) := by

  have t : Term H {old} (old (V := V)) := .inl rfl
  have c := bare_def R names (r := Prod.fst) (j := Prod.snd) (t.fst nat) (Term.snd H _ _)
  have d := bare_def R names (r := fun z : (Old V × Num V) × Num V => z.1.1) (j := Prod.snd)
    ((t.fst nat).fst nat) (Term.snd H _ _)
  have e : Def H (up (up {old (V := V)} nat) nat) (fun z => smallLt H z.2 z.1.2) := by
    letI := numOrder H
    unfold smallLt;exact Def.mem (Term.snd H _ _) ((Term.snd H _ _).fst _)
  refine (c.neg.and ((e.imp d).all (numbers H))).congr ?_
  rintro ⟨x,i⟩
  change _ ↔ (stop_at R names x).choose = i
  have h := (stop_at R names x).choose_spec
  letI := numOrder H
  exact ⟨fun q => le_antisymm (le_of_not_gt fun l => q.1 (h.2 _ l))
    (le_of_not_gt fun l => h.1 (q.2 _ l)),by rintro rfl;exact h⟩

variable {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)]
  {L : ∀ i, R5WClock.LocalOrder H (G i)} {B : Rows H}
  (W : Groups B L) (D : Five H (n+2)) (p : ∀ i, Prices (L i))

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem locate {f : Old V → Num V} (r : Def H (up {old} nat) (fun z => smallLt H z.2 (f z.1))) :
    Calc H {old} f := by
  letI := numOrder H
  let Γ := up {old (V := V)} (nat (V := V))
  have u : Def H (up Γ nat) (fun z => z.2 < f z.1.1) := by
    apply r.comp (fun z : (Old V × Num V) × Num V => (z.1.1,z.2))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact Term.snd H _ _
    obtain rfl : j = old := hj
    exact ((show Term H {old} (old (V := V)) from .inl rfl).fst nat).fst nat
  have t : Def H (up Γ nat) (fun z => z.2 < z.1.2) :=
    Def.mem (Term.snd H _ _) ((Term.snd H _ _).fst _)
  refine ((u.iff t).all (numbers H)).congr ?_
  rintro ⟨x,i⟩
  dsimp only
  exact ⟨fun w => le_antisymm (le_of_not_gt fun a => ((w _).mp a).false)
    (le_of_not_gt fun a => ((w _).mpr a).false),by rintro rfl; simp⟩

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem below {f : Old V → Num V} (r : Calc H {old} f) :
    Def H (up {old} nat) (fun z => smallLt H z.2 (f z.1)) := by
  refine (r.fst nat).bind (numbers H) (S := fun z => smallLt H z.1.2 z.2) ?_
  exact Def.mem ((Term.snd H _ _).fst _) (Term.snd H _ _)

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem early (r : Calc H {old} B.clear) {e : Event (W.source p)} (l : e ≤ R5WChart.middle _) :
    Calc H {old} ((W.scan D p).cut e) := by
  apply locate
  exact ((below r).and ((bare_time D e).comp Prod.snd (by rintro _ rfl;exact Term.snd H _ _))).congr
    fun _ => (W.early D p l _ _).symm

/-- Compare the word of an actual positive occurrence with a fixed price
threshold. The word tests do not refer to cursor values or event stamps. -/
structure Paid (W : Groups B L) : Prop where
  active : Def H (up {old} nat) (fun z => B.active z.1 z.2)
  threshold : ∀ y : B.Occ, ∀ b : Bool, Def H (up {old} nat) (fun z => ∃ l : B.active z.1 z.2,
    W.word ⟨z,l⟩ < W.word y ∨ W.word ⟨z,l⟩ = W.word y ∧ b = true)

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem cuts (r : Calc H {old} B.clear) (paid : Paid W) (e : Event (W.source p)) :
    Calc H {old} ((W.scan D p).cut e) := by
  letI := numOrder H
  rcases R5WChart.cases_event _ e with rfl|⟨j,l,b,rfl⟩|rfl|⟨y,b,rfl⟩|rfl
  · exact early W D p r (R5WChart.bottom _ _)
  · exact early W D p r (R5WChart.by_row _ (by simp [R5WChart.row,R5WChart.empty,R5WChart.middle,
      R5WChart.single,R5WChart.site])).le
  · exact early W D p r le_rfl
  · apply locate
    refine ((below r).or (paid.threshold y b)).congr ?_
    rintro ⟨x,i⟩
    have h := W.positive D p
    change i < B.clear x ∨ (∃ l : B.active x i, _) ↔ i < (W.scan D p).cut _ x
    constructor
    · rintro (l|⟨l,v⟩)
      · rw [R5WChart.Scan.slot]
        exact ⟨l.trans_le (B.le _),by
          change W.due p x i ≤ _
          rw [R5WChart.Groups.due,dif_neg (fun g => l.not_ge g.1)]
          exact ((R5WChart.bare_before _ _).trans (R5WChart.by_row _ (by simp [R5WChart.row,
            R5WChart.middle,R5WChart.paid,R5WChart.single,R5WChart.site]))).le⟩
      exact (h ⟨(x,i),l⟩ y b).mpr v
    intro l
    apply or_iff_not_imp_left.mpr
    intro ne
    have a : B.active x i := ⟨le_of_not_gt ne,((W.scan D p).slot _ _ _).mp l |>.1⟩
    exact ⟨a,(h ⟨(x,i),a⟩ y b).mp l⟩
  rw [show (W.scan D p).cut (R5WChart.last _) = B.len from funext fun x => (W.scan D p).finish x]
  apply locate
  refine ((below r).or paid.active).congr ?_
  rintro ⟨x,i⟩
  exact ⟨fun a => a.elim (fun l => l.trans_le (B.le _)) And.right,
    fun l => or_iff_not_imp_left.mpr (fun t => ⟨le_of_not_gt t,l⟩)⟩
end
end R5WFreeze.Safe
