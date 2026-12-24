import R5WRebaseKeys

/-! Bounded numerical tables of definable entries, including nonstandard lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5WRebase
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest R5WDescent
open OneY.PairPTO.ACA Second Function R5WCode R5WInternal R5WPool R5WBlocks R5WBranches
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local Classical
open R5WKeys (lt_test get_test apply_test ink ink_test mark_lt sum_test)
noncomputable section
variable {U X : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {Γ : Set (X → U)} {m : Nat} {D : Decoder m} {d : Num V → Num V}
  (names : BareRun.Named H)

def Append := len R R.zero = R.zero ∧ ∀ x y, let z := R.S (R.pair x y)
  len R z = R.S (len R x) ∧ get R z (len R x) = y ∧ Agree R z x (len R x)

include names in
theorem append_of {T : R5KProgram.BitTest (good m)} (c : Certified D T) (s : Source R D d)
    (ad : Admissible H (OldInduction.old H ∘ d)) (fall : ∀ i j, i < j → Earlier R (d j) (d i)) : Append R := by
  constructor
  · exact le_antisymm ((s.marked R.zero).2.1.1 _ (zero_le R _)).1 (zero_le R _)
  intro x y z
  obtain ⟨j,l⟩ := R5WMixedRows.unbounded R names ad fall z
  exact (snoc R (c R _ (s.marked j).1).1 l rfl).2

variable {F : Num V → Num V}
include names in
theorem write (app : Append R) (ev : Calc H {nat} F) (n : Num V) :
    ∃ f, len R f = n ∧ ∀ i < n, get R f i = F i := by
  let P := fun n => ∃ f, len R f = n ∧ ∀ i < n, get R f i = F i
  have t : Term H {nat} (nat (V := V)) := .inl rfl
  have read : Def H {nat} P := by
    have a : Calc H (up {nat} nat) (Prod.snd : Num V × Num V → Num V) := Eval.number H (Term.snd H _ _)
    have b : Calc H (up {nat} nat) (Prod.fst : Num V × Num V → Num V) := Eval.number H (t.fst nat)
    have g : Calc H (up (up {nat} nat) nat) (Prod.snd : (Num V × Num V) × Num V → Num V) :=
      Eval.number H (Term.snd H _ _)
    have e := ev.comp (Θ := up (up {nat} nat) nat) (Prod.snd : (Num V × Num V) × Num V → Num V)
      (by rintro _ rfl; exact Term.snd H _ _)
    have w := Eval.num_eq (get_test R names (a.fst nat) g) e
    exact ((Eval.num_eq (apply_test R names (len_pr Raw.PR.id) a) b).and
      (((lt_test R names g (b.fst nat)).imp w).all (numbers H))).ex (numbers H)
  apply names.frame.induction P (read.forget.reals H) _ n
  intro k ih
  rcases R.cases_num k with rfl|⟨v,rfl⟩
  · exact ⟨_,app.1,fun i l => ((zero_le R i).not_gt l).elim⟩
  have l : v < R.S v := (lt_next R).mpr le_rfl
  rw [← congrFun (congrFun R.less v) _] at l
  obtain ⟨f,h,q⟩ := ih v l
  have p := app.2 f (F v)
  dsimp only at p
  rw [h] at p
  refine ⟨_,p.1,fun i e => ?_⟩
  rcases ((lt_next R).mp e).eq_or_lt with rfl|w
  · exact p.2.1
  exact (p.2.2 _ w).trans (q _ w)

include names in
theorem identity (app : Append R) (x : Num V) :
    ∃ f, Cap R x f (phys R x) ∧ Increasing R x f ∧ ∀ i ≤ phys R x, get R f i = i := by
  have v : Calc H {nat} (id : Num V → Num V) := Eval.number H (.inl rfl)
  obtain ⟨f,_,w⟩ := write R names app v (R.S (phys R x))
  have e (i) (l : i ≤ phys R x) : get R f i = i := w i ((lt_next R).mpr l)
  refine ⟨f,⟨e _ le_rfl,fun i hi => by rw [e _ hi.le];exact hi.asymm⟩,?_,e⟩
  intro j hj i hi
  have l := (lt_next R).mp hj
  rw [e _ l,e _ (hi.le.trans l)];exact hi

def tally : Scan where
  hit A z := get A (A.left z) (A.right z) = A.zero
  test := (get_pr Raw.PR.id.left Raw.PR.id.right).eq Raw.PR.zero

theorem tally_sees (x i : Num V) : tally.sees R x i ↔ get R x i = R.zero := by
  simp only [Scan.sees,tally,R.left_pair,R.right_pair]

def Flags (x : Old V) (a : O H) (n f : Num V) :=
  ∀ i < n, tally.sees R f i ↔ ink R H x (R.S i) < a

include names in
theorem flags (app : Append R) (x : Old V) (a : O H) (n : Num V) : ∃ f, Flags R x a n f := by
  let P := fun i => ink R H x (R.S i) < a
  let F := fun i => if P i then R.zero else R.one
  have t : Calc H {nat} (id : Num V → Num V) := Eval.number H (.inl rfl)
  have q : Eval H {nat} mark (fun _ : Num V => a) :=
    (R5WFreeze.Safe.eq_mark (x := fun _ => a) (y := Prod.snd)
      (Term.const H (.old (obj H a).property)) (Term.snd H _ _))
  have p : Def H {nat} P := mark_lt (ink_test R names (x := fun _ => x) (Term.const H (.old x.property))
    (apply_test R names Raw.PR.id.succ t)) q
  have read : Calc H {nat} F := by
    have z : Calc H {nat} (fun _ : Num V => R.zero) := Eval.constant H _
    have u : Calc H {nat} (fun _ : Num V => R.one) := Eval.constant H _
    refine (((p.fst nat).and z).or ((p.neg.fst nat).and u)).congr ?_
    intro v
    change (P v.1 ∧ R.zero = v.2 ∨ ¬P v.1 ∧ R.one = v.2) ↔ F v.1 = v.2
    by_cases h : P v.1 <;> simp [F,h]
  obtain ⟨f,_,s⟩ := write R names app read n
  refine ⟨f,fun i hi => ?_⟩
  rw [tally_sees,s i hi]
  have nz : R.one ≠ R.zero := (show R.zero < R.one from (lt_next R).mpr le_rfl).ne'
  change F i = R.zero ↔ P i
  by_cases h : P i <;> simp [F,h,nz]

variable {x : Old V} {a b : O H} {n f g : Num V}

theorem count_le (s : Flags R x a n f) (t : Flags R x b n g) (h : a ≤ b) :
    ∀ j, j ≤ n → tally.count R f j ≤ tally.count R g j := by
  apply induction_num R ((R.M.idFn.le (R.M.K n)).imp ((tally.admitted R f).le (tally.admitted R g)))
  · intro _;rw [tally.init,tally.init]
  intro j ih l
  have u := (next R).mp l
  have e := ih u.le
  rw [tally.step,tally.step]
  split
  · rename_i hit
    rw [if_pos ((t j u).mpr (((s j u).mp hit).trans_le h))]
    exact (next R).mpr ((lt_next R).mpr e)
  split
  · exact (lt_next R).mpr e |>.le
  exact e

theorem count_lt (s : Flags R x a n f) (t : Flags R x b n g) (h : a < b)
    {i : Num V} (l : i < n) (v : ink R H x (R.S i) = a) : tally.count R f n < tally.count R g n := by
  suffices ∀ j, j ≤ n → i < j → tally.count R f j < tally.count R g j from this n le_rfl l
  apply induction_num R ((R.M.idFn.le (R.M.K n)).imp (((R.M.K i).lt R.M.idFn).imp
    ((tally.admitted R f).lt (tally.admitted R g))))
  · exact fun _ h => ((zero_le R _).not_gt h).elim
  intro j ih lj ij
  have u := (next R).mp lj
  rw [tally.step,tally.step]
  rcases ((lt_next R).mp ij).eq_or_lt with rfl|lt
  · rw [if_neg (mt (s i l).mp v.not_lt),if_pos ((t i l).mpr (v.trans_lt h))]
    exact (lt_next R).mpr (count_le R s t h.le i l.le)
  have e := ih u.le lt
  split
  · rename_i hit
    rw [if_pos ((t j u).mpr (((s j u).mp hit).trans_le h.le))]
    exact (lt_next R).mpr ((next R).mpr e)
  split
  · exact (lt_next R).mpr e.le
  exact e

variable (app : Append R)

def score (x : Old V) (n : Num V) (a : O H) := tally.count R (flags R names app x a n).choose n

include names app

theorem score_eq (s : Flags R x a n f) : score R names app x n a = tally.count R f n :=
  le_antisymm (count_le R (flags R names app x a n).choose_spec s le_rfl n le_rfl)
    (count_le R s (flags R names app x a n).choose_spec le_rfl n le_rfl)

theorem score_mono (x : Old V) (n : Num V) (l : a ≤ b) :
    score R names app x n a ≤ score R names app x n b :=
  count_le R (flags R names app x a n).choose_spec (flags R names app x b n).choose_spec l n le_rfl

theorem score_lt {i : Num V} (l : i < n) (v : ink R H x (R.S i) = a) (h : a < b) :
    score R names app x n a < score R names app x n b :=
  count_lt R (flags R names app x a n).choose_spec (flags R names app x b n).choose_spec h l v

omit app in
theorem flags_test (x : Old V) (n : Num V) {A : X → O H} {F : X → Num V}
    (t : Term H Γ (mark ∘ A)) (u : Term H Γ (nat ∘ F)) : Def H Γ (fun z => Flags R x (A z) n (F z)) := by
  have j : Calc H (up Γ nat) (Prod.snd : X × Num V → Num V) := Eval.number H (Term.snd H _ _)
  have a : Eval H (up Γ (nat (V := V))) mark (A ∘ Prod.fst) :=
    R5WFreeze.Safe.eq_mark (x := fun z : (X × Num V) × O H => A z.1.1) (y := Prod.snd)
      ((t.fst (nat (V := V))).fst mark) (Term.snd H _ _)
  have p := mark_lt (ink_test R names (x := fun _ => x) (Term.const H (.old x.property))
    (apply_test R names Raw.PR.id.succ j)) a
  have b := Eval.num_eq (get_test R names (Eval.number H (a := F ∘ Prod.fst) (u.fst nat)) j)
    (Eval.constant H R.zero)
  refine (((lt_test R names j (Eval.constant H n)).imp (b.iff p)).all (numbers H)).congr ?_
  intro z;simp only [Flags,tally_sees,comp_apply]

theorem score_test (x : Old V) (n : Num V) {A : X → O H} (a : Eval H Γ mark A) :
    Calc H Γ (fun v => score R names app x n (A v)) := by
  refine (a.fst nat).bind (R5WFreeze.Safe.marks H) (S := fun z => score R names app x n z.2 = z.1.2) ?_
  have test := flags_test R names x n (Γ := up (up (up Γ nat) mark) nat)
    (A := fun v : ((X × Num V) × O H) × Num V => v.1.2) (F := Prod.snd)
    ((Term.snd H _ _).fst _) (Term.snd H _ _)
  have fn : Calc H (up (up (up Γ nat) mark) nat) (Prod.snd : ((X × Num V) × O H) × Num V → Num V) :=
    Eval.number H (Term.snd H _ _)
  have v := apply_test R names tally.count_pr (R5WKeys.pair_test R names fn (Eval.constant H n))
  have eq := Eval.num_eq v (Eval.number H (a := fun z => z.1.1.2) (((Term.snd H _ _).fst _).fst _))
  refine ((test.and eq).ex (numbers H)).congr ?_
  intro z
  constructor
  · rintro ⟨f,t,h⟩;exact (score_eq R names app t).trans h
  intro e;exact ⟨_,(flags R names app x z.2 n).choose_spec,e⟩
end
end R5WRebase
