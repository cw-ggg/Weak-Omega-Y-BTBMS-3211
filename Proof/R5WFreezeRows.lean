import R5WFreezeStage
import R5WChartRead
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WFreeze
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
open Classical
variable (names : BareRun.Named H) {x : Old V} {z : Num V} {f : Old V}

def address (H : HeadData V) (x : Old V) :=
  if h : ∃ z g, Load R H x z g then h.choose else R.zero

theorem address_eq (l : Load R H x z f) : address R H x = z := by
  have h : ∃ z g, Load R H x z g := ⟨_,_,l⟩
  rw [address,dif_pos h]
  exact (Load.unique R h.choose_spec.choose_spec l).1

include names in
theorem address_read : Calc H {old} (address R H) := by
  have t : Term {old} (old (V := V)) := .inl rfl
  have q : Def V (up {old} nat) (fun v => ∃ g, Load R H v.1 v.2 g) :=
    (load_def R names (x := fun v : (Old V × Num V) × Old V => v.1.1) (z := fun v => v.1.2) (g := Prod.snd)
      ((t.fst nat).fst old) ((Term.snd _ _).fst _) (Term.snd _ _)).ex (olds H)
  refine (q.or (((q.ex (numbers H)).neg.fst nat).and (Def.eq (Term.const R.zero.val) (Term.snd _ _)))).congr ?_
  rintro ⟨x,i⟩
  change _ ↔ address R H x = i
  by_cases h : ∃ z g, Load R H x z g
  · refine ⟨fun p => ?_,?_⟩
    · obtain ⟨_,l⟩ := p.resolve_right fun e => e.1 h
      exact address_eq R l
    rintro rfl
    rw [address,dif_pos h]
    exact .inl h.choose_spec
  rw [address,dif_neg h]
  exact ⟨fun p => Subtype.ext (p.resolve_left (fun l => h ⟨_,l⟩)).2,fun p => .inr ⟨h,congrArg Subtype.val p⟩⟩

include names in
theorem column_read {F : Raw.Func} (h : Raw.PR F) : Calc H {old} (F R ∘ address R H) := by
  obtain ⟨g,e⟩ := run_graph R names h
  refine ((address_read R names).fst nat).bind (numbers H) (S := fun v => F R v.2 = v.1.2) ?_
  exact (Def.entry (Term.const g.val) (Term.snd _ _) ((Term.snd _ _).fst _)).congr
    fun _ => (e _ _).trans eq_comm

def bareSlot (H : HeadData V) (x : Old V) (i : Num V) :=
  let c := head R (address R H x)
  i < len R c ∧ R.right (get R c i) = R.zero

include names in
theorem bare_def {r : X → Old V} {j : X → Num V} (a : Term Γ (old ∘ r)) (b : Term Γ (nat ∘ j)) :
    Def V Γ (fun v => bareSlot R H (r v) (j v)) := by
  have c := (address_read R names).comp (Θ := Γ) r (by rintro _ rfl; exact a)
  refine c.bind (numbers H) (S := fun v => j v.1 < len R (head R v.2) ∧
    R.right (get R (head R v.2) (j v.1)) = R.zero) ?_
  have z := loc_pr.comp Raw.PR.id.left
  have y := get_pr z.left.left z.right
  have e := test_def R names ((Raw.PR.id.right.lt (len_pr y)).and ((get_pr y Raw.PR.id.right).right.eq Raw.PR.zero))
    (z := Prod.snd) (y := j ∘ Prod.fst) (Term.snd Γ nat) (b.fst nat)
  simp only [R.left_pair,R.right_pair,comp_apply] at e
  exact e

include names in
theorem stop_at (x : Old V) :
    ∃ j, ¬bareSlot R H x j ∧ ∀ i, (letI := numOrder H; i < j) → bareSlot R H x i := by
  have t := bare_def R names (Γ := {nat}) (r := fun _ => x) (j := id) (Term.const _) (.inl rfl)
  obtain ⟨j,n,m⟩ := leastNum H t.neg ⟨len R (head R (address R H x)),fun l => lt_irrefl _ l.1⟩
  exact ⟨_,n,fun i l => not_not.mp (m i l)⟩

def clear (x : Old V) := (stop_at R names x).choose

def smallLt (H : HeadData V) (i j : Num V) := letI := numOrder H; i < j
def firstIndex (H : HeadData V) (i : Num V) := letI := numOrder H; min i (R5WRegister.num H 1)

theorem clear_read : Calc H {old} (clear R names) := by

  have t : Term {old} (old (V := V)) := .inl rfl
  have c := bare_def R names (r := Prod.fst) (j := Prod.snd) (t.fst nat) (Term.snd _ _)
  have d := bare_def R names (r := fun z : (Old V × Num V) × Num V => z.1.1) (j := Prod.snd)
    ((t.fst nat).fst nat) (Term.snd _ _)
  have e : Def V (up (up {old (V := V)} nat) nat) (fun z => smallLt H z.2 z.1.2) := by
    letI := numOrder H
    unfold smallLt;exact Def.mem (Term.snd _ _) ((Term.snd _ _).fst _)
  refine (c.neg.and ((e.imp d).all (numbers H))).congr ?_
  rintro ⟨x,i⟩
  change _ ↔ (stop_at R names x).choose = i
  have h := (stop_at R names x).choose_spec
  letI := numOrder H
  exact ⟨fun q => le_antisymm (le_of_not_gt fun l => q.1 (h.2 _ l))
    (le_of_not_gt fun l => h.1 (q.2 _ l)),by rintro rfl;exact h⟩

def rows : R5WChart.Rows H where
  len x := len R (head R (address R H x))
  clear := clear R names
  le := by
    intro x
    have e : ¬smallLt H (len R (head R (address R H x))) (clear R names x) :=
      fun t => lt_irrefl _ ((stop_at R names x).choose_spec.2 _ t).1
    letI := numOrder H
    exact le_of_not_gt e
  lengths := column_read R names (len_pr (get_pr loc_pr.left.left loc_pr.right))
  counts := clear_read R names

include names in
theorem cost_read : Eval V {old} mark
    (fun x => HeadClock.cast H (charge R (loc R (address R H x)))) := by
  have c := column_read R names (charge_pr.comp loc_pr)
  refine (c.fst mark).bind (numbers H) (S := fun v => HeadClock.cast H v.2 = v.1.2) ?_
  exact eq_mark (x := fun v : (Old V × O H) × Num V => HeadClock.cast H v.2) (y := fun v => v.1.2)
    (Term.snd _ _) ((Term.snd _ _).fst _)

def rank (p : Ranking H) : Ranking H :=
  ⟨_,p.code,cost_read R names,p.codeDef,p.inj⟩

theorem rank_at (p : Ranking H) (q : Load R H x z f) :
    (rank R names p).size x = HeadClock.cast H (charge R (loc R z)) :=
  congrArg (fun i => HeadClock.cast H (charge R (loc R i))) (address_eq R q)

include names in
theorem one : R.one = R5WRegister.num H 1 := by
  have e : R.zero = R5WRegister.num H 0 := by
    apply le_antisymm (R5WBlocks.zero_le R _)
    exact le_of_not_gt fun l => (PacketTower.zero H).choose_spec.2 R.zero.val (cast_order R names l)
  have eq (j) : j < R.one ↔ j < R5WRegister.num H 1 := by
    rw [RawModel.one,R5WBlocks.lt_next,← (cast_order R names).lt_iff_lt]
    change _ ↔ HeadClock.cast H j < HeadClock.cast H (bump H (R5WRegister.num H 0))
    rw [bump_cast,lt_next_iff,(cast_order R names).le_iff_le,e]
  exact le_antisymm (le_of_not_gt fun h => ((eq _).mp h).false) (le_of_not_gt fun h => ((eq _).mpr h).false)

include names in
theorem init (l : Load R H x z f) {i : Num V} (a : Reply R (head R z) i) :
    (firstIndex H ((rows R names).clear x)) = start R z := by
  have e (i j : Num V) : i < j ↔ smallLt H i j := (cast_order R names).lt_iff_lt.symm
  have c := (stop_at R names x).choose_spec
  have w : bareSlot R H x R.zero ↔ R.right (get R (head R z) R.zero) = R.zero := by
    have pos : R.zero < len R (head R z) := a.elim
      (fun v => (R5WBlocks.zero_le R _).trans_lt v.2.1) (fun v => v.2.1)
    rw [bareSlot,address_eq R l]
    exact and_iff_right pos
  have zer := R5WBlocks.zero_le R (clear R names x)
  have short : clear R names x = R.zero ↔ ¬bareSlot R H x R.zero := by
    exact ⟨fun t => t ▸ (show ¬bareSlot R H x (clear R names x) from c.1),fun h =>
      (zer.eq_or_lt.resolve_right fun s => h (c.2 _ ((e _ _).mp s))).symm⟩
  unfold start
  split <;> rename_i q
  · have pos := zer.lt_of_ne fun h => short.mp h.symm (w.mpr q)
    have le : R5WRegister.num H 1 ≤ clear R names x := (one R names) ▸ (R5WBlocks.next R).mpr pos
    have cmp := (cast_order R names).monotone le
    have o := one R names
    letI := numOrder H
    exact (min_eq_right ((cast_strict H).le_iff_le.mp cmp)).trans o.symm
  have eq : (rows R names).clear x = R.zero := short.mpr (mt w.mp q)
  have cmp := (cast_order R names).monotone (R5WBlocks.zero_le R (R5WRegister.num H 1))
  rw [eq]
  letI := numOrder H
  exact min_eq_left ((cast_strict H).le_iff_le.mp cmp)

variable {n : ℕ} {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)]
  {L : ∀ i, R5WClock.LocalOrder H (G i)}

theorem physical (D : Five H (n+2)) (W : R5WChart.Groups (rows R names) L) (p : ∀ i, Prices (L i)) :
    Physical R (W.scan D p) where
  first x _ _ l _ a := (W.first_cut D p x).trans (init R names l a)
end
end R5WFreeze
