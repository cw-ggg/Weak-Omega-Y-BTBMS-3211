import R5WCodeGuard

/-! Interpret the numeric projection and the tie breaker by actual program
composition. These equations hold in every raw arithmetic model. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5WCode
open TBMS.Native WeakE Encodable Denumerable OneY.PairPTO.ACA OneY.PairPTO.Calibration
open R5KProgram (Built BitTest bitTest build)
open Nat.Partrec (Code)

def physical (n i : Nat) := encode (word n (check n) i)
def allowed (n i : Nat) := (rows (ofNat Expr i)).all (rowOK n) = true
def precedes (i j : Nat) := ExprLt (ofNat Expr i) (ofNat Expr j)

structure Decoder (n : Nat) where
  output : Code
  graph : Built (physical n) output
  history : BitTest (fun i _ => carrier n (check n) i)
  audit : BitTest (fun i _ => allowed n i)
  compare : BitTest precedes

theorem decoder (n : Nat) : Nonempty (Decoder n) := by
  obtain ⟨P⟩ := compiled n
  have hp : Primrec (physical n) := Primrec.encode.comp (Primrec.option_getD.comp
    (pr_read _ (pr_check n)) (Primrec.const Expr.nil))
  obtain ⟨o,g⟩ := build (Primrec.nat_iff.mp hp)
  have a : PrimrecPred (allowed n) := Primrec.eq.comp
    (pr_all (f := fun _ => rowOK n) (pr_rows.comp (Primrec.ofNat Expr))
      (.mk ((pr_rowOK n).comp Primrec.snd))) (Primrec.const true)
  obtain ⟨d⟩ := bitTest (R := fun i _ => allowed n i) (a.comp Primrec.fst)
  obtain ⟨r⟩ := bitTest (R := precedes) (R5KProgram.pr_lt.comp
    ((Primrec.ofNat Expr).comp Primrec.fst) ((Primrec.ofNat Expr).comp Primrec.snd))
  exact ⟨⟨o,g,P.domain,d,r⟩⟩

variable {n i j : Nat} {N : Type} {W : Nat → N → N → Prop}

/-- `value` denotes the unique output of a fixed total program in a model. -/
noncomputable def value (D : Decoder n) : Raw.Func :=
  fun R i => (R.total D.output D.graph.bounded i).choose

theorem value_pr (D : Decoder n) : Raw.PR (value D) :=
  ⟨D.output,D.graph.bounded,fun R i => (R.total D.output D.graph.bounded i).choose_spec⟩

theorem value_graph (D : Decoder n) [LinearOrder N] [Zero N] (R : RawModel W) (x y : N) :
    W (Raw.runIndex D.output) x y ↔ y = value D R x :=
  (R.graph _ _ _).trans (R.run_iff (R.total D.output D.graph.bounded x).choose_spec)

theorem value_std (D : Decoder n) (i : Nat) : value D RawModel.standardModel i = physical n i := by
  symm; rw [← value_graph,Raw.standard_run,D.graph.eval]; exact Part.mem_some _

theorem call_pr (c : Code) (hc : NoSearch c) {f g : Raw.Func}
    (hf : Raw.PR f) (hg : Raw.PR g) :
    Raw.PRPred (fun {_} _ _ {W} R x => W (indexOf c) (f R x) (g R x)) := by
  obtain ⟨a,ha,k⟩ := hf.pair hg
  exact ⟨.comp c a,⟨hc,ha⟩,fun R x => (R.comp_eval (k R x)).trans (R.test _ _ _).symm⟩

namespace Decoder
variable (D : Decoder n)

def accepted : Raw.Pred := fun {_} _ _ {W} R i =>
  W (indexOf D.history.program) i i ∧ (i = R.zero ∨
    W (indexOf D.audit.program) (value D R i) (value D R i))

def edge : Raw.Pred := fun {_} _ _ {W} R a =>
  let i := R.left a
  let j := R.right a
  i ≠ R.zero ∧ (j = R.zero ∨ W (indexOf D.compare.program) (value D R i) (value D R j) ∨
    (value D R i = value D R j ∧ i < j))

theorem accepted_pr : Raw.PRPred D.accepted :=
  (call_pr _ D.history.bounded Raw.PR.id Raw.PR.id).and ((Raw.PR.id.eq Raw.PR.zero).or
    (call_pr _ D.audit.bounded (value_pr D) (value_pr D)))

theorem edge_pr : Raw.PRPred D.edge := by
  have x := (value_pr D).comp Raw.PR.id.left
  have y := (value_pr D).comp Raw.PR.id.right
  exact (Raw.PR.id.left.eq Raw.PR.zero).neg.and ((Raw.PR.id.right.eq Raw.PR.zero).or
    ((call_pr _ D.compare.bounded x y).or ((x.eq y).and (Raw.PR.id.left.lt Raw.PR.id.right))))

theorem accepted_std (i : Nat) : D.accepted RawModel.standardModel i ↔ carrier n (check n) i := by
  simp only [accepted,D.history.std,D.audit.std,value_std,allowed,physical,ofNat_encode]
  apply and_iff_left_of_imp
  intro h
  change i = 0 ∨ _
  rcases Nat.eq_zero_or_pos i with e|l
  · exact .inl e
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨_,w,ok⟩ := positive_iff.mp ⟨_,l,hx⟩
  rw [word_eq hx]
  simp only [check,Bool.and_eq_true] at ok
  exact .inr ok.2

theorem all_below (n i : Nat) (e : i ≠ 0) : ExprLt (word n (check n) i) (Fn n) := by
  cases h : read n (check n) i with
  | none => rw [word,h]; rfl
  | some x =>
    rw [word_eq h]
    exact path_lt (positive_iff.mp ⟨i,Nat.pos_of_ne_zero e,h⟩).1 (generatedFn n)

theorem edge_std (i j : Nat) : D.edge RawModel.standardModel (Nat.pair i j) ↔
    earlier n (check n) i j := by
  change D.edge RawModel.standardModel (RawModel.standardModel.pair i j) ↔ _
  simp only [edge,Raw.left_pair,Raw.right_pair,value_std,D.compare.std,precedes,physical,
    ofNat_encode,encode_injective.eq_iff,earlier]
  change (i ≠ 0 ∧ (j = 0 ∨ _)) ↔ _
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j; simp [irrefl]
    have t := all_below n j hj
    have a : ¬ExprLt (Fn n) (word n (check n) j) := fun l => irrefl _ (_root_.trans l t)
    have b : Fn n ≠ word n (check n) j := fun h => irrefl _ (h ▸ t)
    change (_ ∧ _) ↔ ExprLt (Fn n) _ ∨ (Fn n = _ ∧ _)
    simp [a,b]
  · by_cases hj : j = 0
    · subst j; exact iff_of_true ⟨hi,.inl rfl⟩ (.inl (all_below _ _ hi))
    simp [hi,hj]

/-- Compilation at the raw-model level preserves the projection, the isolated
maximum and natural tie breaks on every input in every arithmetic model. -/
structure Linked (P : Programs n (check n)) : Prop where
  dom : ∀ {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
    (R : RawModel W) (i : N), W (indexOf P.domain.program) i i ↔ D.accepted R i
  rel : ∀ {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
    (R : RawModel W) (i j : N), W P.rel i j ↔ i ≠ R.zero ∧
      (j = R.zero ∨ W (indexOf D.compare.program) (value D R i) (value D R j) ∨
        (value D R i = value D R j ∧ i < j))

theorem link : ∃ P, D.Linked P := by
  obtain ⟨d,hd⟩ := R5KProgram.Finite.uniformTest
    (r := fun i _ => carrier n (check n) i) (D.accepted_pr.pre Raw.PR.id.left)
    (fun i j => by
      change D.accepted RawModel.standardModel (RawModel.standardModel.left
        (RawModel.standardModel.pair i j)) ↔ _
      rw [RawModel.standardModel.left_pair]; exact D.accepted_std i)
  obtain ⟨r,hr⟩ := R5KProgram.Finite.uniformTest D.edge_pr D.edge_std
  refine ⟨⟨pr_check n,d,r⟩,?_,?_⟩
  · intro N _ _ W R i; exact (hd R i i).trans (by rw [R.left_pair])
  · intro N _ _ W R i j; exact (hr R i j).trans (by simp only [edge,R.left_pair,R.right_pair])

end Decoder
end R5WCode
