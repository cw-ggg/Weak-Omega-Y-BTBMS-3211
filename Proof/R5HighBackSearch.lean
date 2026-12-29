import R5HighBackDecode

/-! 用数值程序的真对角句转移验史见证。搜索无解时可无定义。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5HighBack
open OmegaY.PTO.Gap OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Geo
open Thin Reduct HeadClock.OldDef R5HighUp R5WCode
open Nat.Partrec (Code)

/-- 由无搜索的测试构造半判定程序。它的对角真值恰是内部见证的存在性。 -/
theorem existentialTest {p : Raw.Pred} (hp : Raw.PRPred p) :
    ∃ t : ℕ, ∀ {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}
      (R : RawModel W) (x : N), W t x x ↔ ∃ i, p R (R.pair x i) := by
  obtain ⟨c,hc,spec⟩ := hp.neg
  let d : Code := .comp (.rfind' (Raw.bit c)) (.pair .left .zero)
  refine ⟨indexOf (.comp (.const 1) d),?_⟩
  intro N l z W R x
  have test (i) : R.run (Raw.bit c) (R.pair x i) R.zero ↔ p R (R.pair x i) := by
    have one := (R.bit_iff c hc (R.pair x i)).trans (spec R _)
    constructor
    · intro a
      by_contra b
      exact R.one_ne_zero (R.functional _ _ _ _ (one.mpr b) a)
    intro a
    exact (R.bit_output c hc _).resolve_right fun b => one.mp b a
  have dom (i) : R.run d (R.pair x x) i ↔ ¬W lessIndex i R.zero ∧
      p R (R.pair x i) ∧ ∀ j, ¬W lessIndex j R.zero → W lessIndex j i →
        ∃ v, R.run (Raw.bit c) (R.pair x j) v ∧ v ≠ R.zero := by
    unfold d
    rw [R.comp_eval (R.pair_eval (R.left_eval _ _) (R.zero_eval _)),R.rfind_eq,test]
  rw [R.test,R.comp_eq]
  constructor
  · rintro ⟨i,hi,_⟩
    exact ⟨i,((dom i).mp hi).2.1⟩
  intro yes
  have small : Ad R.M (fun i => p R (R.pair x i)) := by
    have a := R.relation (Raw.runIndex (Raw.bit c)) ((R.M.K x).pair R.M.idFn) (R.M.K R.zero)
    refine a.of_eq fun i => ?_
    rw [← R.p,R.graph,test]
  obtain ⟨i,hi,minimal⟩ := R.M.least small yes
  refine ⟨i,(dom i).mpr ⟨?_,hi,?_⟩,R.one_eval _⟩
  · rw [R.less,R.z]
    exact not_lt.mpr (R.M.zero i)
  intro j _ lt
  rw [R.less] at lt
  have neg : ¬p R (R.pair x j) := fun h => (not_lt.mpr (minimal j h)) lt
  exact ⟨R.one,(R.bit_iff c hc _).mpr ((spec R _).mpr neg),R.one_ne_zero⟩

/-- 以候选数对的末坐标为历史码，首坐标为要求的终词。 -/
noncomputable def matchHistory {k : ℕ} (D : Decoder k) : Raw.Pred := fun {_} _ _ {W} R a =>
  R.right a ≠ R.zero ∧ W (indexOf D.history.program) (R.right a) (R.right a) ∧
    R.left a = value D R (R.right a)

theorem match_pr {k : ℕ} (D : Decoder k) : Raw.PRPred (matchHistory D) :=
  (Raw.PR.id.right.eq Raw.PR.zero).neg.and
    ((call_pr D.history.program D.history.bounded Raw.PR.id.right Raw.PR.id.right).and
      (Raw.PR.id.left.eq ((value_pr D).comp Raw.PR.id.right)))

theorem historyTest (k : ℕ) : ∃ t : ℕ,
    ∀ {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}
      (_R : RawModel W) (x : N), W t x x ↔ ∃ i, ¬ W Raw.zeroIndex i i ∧
        W (indexOf (decoderFor k).history.program) i i ∧ W (Raw.runIndex (decoderFor k).output) i x := by
  obtain ⟨t,s⟩ := existentialTest (match_pr (decoderFor k))
  refine ⟨t,?_⟩
  intro N l z W R x
  rw [s R]
  simp only [matchHistory,R.left_pair,R.right_pair,R.zero_graph,value_graph (decoderFor k) R,ne_eq]

variable {E : Base} {k n : ℕ}

/-- 仅用上游的 Ready 和 Checks。对每个终词恢复一份非空、通过检验的内部历史。 -/
theorem checkedVertex (r : Ready E) (c : Checks E k n) (x : Num E.V)
    (a : terminal k n (Eliminate.relation E.H) x) :
    (decoderFor k).vertex (Eliminate.relation E.H) x := by
  obtain ⟨t,law⟩ := historyTest k
  have test : checked k n t := by
    intro y l
    apply (law RawModel.standardModel _).mpr
    obtain ⟨i,e⟩ := covers k n y l
    have d := (spec k n i).mpr ⟨y,l,e⟩
    have pair := (history_truth k n).2 (fun _ => i)
    have h := (Formula.forget_real _ (history_truth k n).1 standard (fun _ => True)
      (fun _ => False) (fun _ => i) (fun _ _ => False)).mpr pair
    rw [historyFormula,Formula.real_imp,Descent.domain_real] at h
    refine ⟨i,(h d).1,(h d).2,?_⟩
    rw [Raw.standard_run,(decoderFor k).graph.eval,Part.mem_some_iff,physical,word_eq e]
  obtain ⟨l,z,⟨R⟩⟩ := R5WInternal.named_arithmetic r.names
  have eq : Eliminate.relation E.H = Tests E.V :=
    funext fun j => funext fun i => funext fun y => propext (r.names.ok j i y)
  have hit := c t test x a
  refine ⟨c _ (audit_checked k n) x a,?_⟩
  rw [eq] at hit ⊢
  exact (law R x).mp hit

#print axioms existentialTest
#print axioms matchHistory
#print axioms match_pr
#print axioms historyTest
#print axioms checkedVertex
end R5HighBack
