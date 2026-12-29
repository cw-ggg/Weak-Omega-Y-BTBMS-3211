import R5TriProbeRank
import R5WEqualityAudit

/-! 将真实历史域限制到 A(k,n+1) 的闭前段，原比较保持不变。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5HighUp
open R5WCode R4Reverse R5WEqualityWindow R5TriProbe
open TBMS.Native WeakE OmegaY.PTO.Gap OneY.PairPTO.ACA Ordinal
open Primrec (fst snd const)
noncomputable section

/-- 先固定历史域及比较程序，用全部模型的结论验证它。 -/
def decoderFor (k : ℕ) := R5WReselectReview.extend (R5WEqualityAudit.checks k)

def underlying (k : ℕ) := (decoderFor k).link.choose

theorem linked (k : ℕ) : (decoderFor k).Linked (underlying k) :=
  (decoderFor k).link.choose_spec

def history (k : ℕ) := (underlying k).guard (Classical.choice (underlying k).protect)

theorem models (k : ℕ) : AllModels (k+1) (history k).dom (history k).rel :=
  Decoder.models (linked k) (Classical.choice (underlying k).protect) (R5WEqualityAudit.all_models k)

def original (k : ℕ) := (history k).order (models k)

theorem original_proof (k : ℕ) : Original.proves (k+1) (original k) :=
  proves_of_valid (models k)

def lastWord (k n : ℕ) := R4Validity.enc (A k (n+1))

def closed (k n i : ℕ) := carrier k (check k) i ∧
  (ExprLt (word k (check k) i) (lastWord k n) ∨ word k (check k) i = lastWord k n)

theorem pr_closed (k n : ℕ) : PrimrecPred (closed k n) := by
  have w : Primrec (word k (check k)) :=
    Primrec.option_getD.comp (pr_read k (pr_check k)) (const Expr.nil)
  exact (pr_carrier k (pr_check k)).and ((R5KProgram.pr_lt.comp w (const (lastWord k n))).or
    (Primrec.eq.comp w (const (lastWord k n))))

def test (k n : ℕ) : R5KProgram.BitTest (fun i _ => closed k n i) :=
  Classical.choice (R5KProgram.bitTest ((pr_closed k n).comp fst))

def domain (k n : ℕ) := some (indexOf (test k n).program)

theorem inside (k n i : ℕ) : Descent.inside standard (domain k n) i ↔ closed k n i :=
  (test k n).std i i

theorem subset (k n i : ℕ) (h : Descent.inside standard (domain k n) i) :
    Descent.inside standard (original k).dom i :=
  ((history k).inside i).mpr ((inside k n i).mp h).1

/-- 只更换域测试，连按自然数码消歧的分支也保留。 -/
def restricted (k n : ℕ) : Declared.Order where
  dom := domain k n
  rel := (original k).rel
  domain_dec := ((pr_closed k n).of_eq fun i => (inside k n i).symm).computablePred
  edge_dec := by
    have a := pr_closed k n
    refine ((a.comp fst).and ((a.comp snd).and ((pr_earlier k (pr_check k)).comp fst snd))).computablePred.of_eq ?_
    intro z
    change _ ↔ Descent.restrict standard (domain k n) (history k).rel z.1 z.2
    simp only [Descent.restrict,inside,(history k).spec.rel]
  wo := by
    letI : IsWellOrder (Domain (original k)) (edge (original k)) := (original k).wo
    let f : edgeAt standard (domain k n) (original k).rel ↪r edge (original k) := {
      toFun := fun x => ⟨x.val,subset k n _ x.property⟩
      inj' := fun _ _ h => Subtype.ext (congrArg (fun a : Domain (original k) => a.val) h)
      map_rel_iff' := Iff.rfl }
    exact f.isWellOrder

theorem spec (k n i : ℕ) : Descent.inside standard (restricted k n).dom i ↔
    ∃ x : BTBMS.Std, x.val ≤ A k (n+1) ∧ read k (check k) i = some (R4Validity.enc x.val) := by
  rw [show (restricted k n).dom = domain k n from rfl,inside]
  constructor
  · rintro ⟨h,l⟩
    obtain ⟨w,e⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨x,s,rfl⟩ := (R4Validity.generated_iff _).mp (R5WCode.generated e)
    refine ⟨⟨x,s⟩,?_,e⟩
    rw [word_eq e] at l
    exact l.elim (fun t => ((R4Validity.lt_iff _ _).mp t).le)
      (fun t => (R4Validity.enc_injective t).le)
  · rintro ⟨x,h,e⟩
    refine ⟨by rw [carrier,e]; rfl,?_⟩
    rw [word_eq e]
    exact h.lt_or_eq.imp (R4Validity.lt_iff _ _).mpr (congrArg R4Validity.enc)

theorem covers (k n : ℕ) (x : BTBMS.Std) (hx : x.val ≤ A k (n+1)) :
    ∃ i, read k (check k) i = some (R4Validity.enc x.val) := by
  have lt : x.val < (term k).val := hx.trans_lt ((children k n).2.trans (upper k))
  obtain ⟨a,rfl⟩ := (R4Validity.read_range x).mpr (lt.le.trans (R4Validity.read_le _))
  rw [R4Validity.read_eq]
  exact (history k).covered (models k) (total_check k)
    ⟨a,.inl ((R4Validity.read_lt_iff _ _).mp lt)⟩

abbrev ClosedPoint (k n : ℕ) := {x : BTBMS.Std // x.val ≤ A k (n+1)}
variable {k n : ℕ}

def put (x : ClosedPoint k n) : Domain (restricted k n) :=
  ⟨Nat.find (covers k n x.val x.property),
    (spec k n _).mpr ⟨x.val,x.property,Nat.find_spec (covers k n x.val x.property)⟩⟩

theorem read_put (x : ClosedPoint k n) :
    read k (check k) (put x).val = some (R4Validity.enc x.val.val) :=
  Nat.find_spec (covers k n x.val x.property)

theorem compute_put (x : ClosedPoint k n) :
    seek k (check k) (R4Validity.enc x.val.val) = Part.some (put x).val := by
  rw [seek_eq]
  exact ⟨read_put x,fun j lt e => (not_lt.mpr (Nat.find_min' (covers k n x.val x.property) e)) lt⟩

theorem compare (x y : ClosedPoint k n) :
    edge (restricted k n) (put x) (put y) ↔ x.val.val < y.val.val := by
  change standard (history k).rel (put x).val (put y).val ↔ _
  rw [(history k).spec.rel,R5WCode.earlier,word_eq (read_put x),word_eq (read_put y),R4Validity.lt_iff]
  refine ⟨?_,Or.inl⟩
  rintro (l|⟨e,h⟩)
  · exact l
  · have eq : x = y := Subtype.ext (Subtype.ext (R4Validity.enc_injective e))
    exact False.elim ((congrArg (fun z => (put z).val) eq).not_lt h)

/-- 以端点码为上限嵌入严格前段，保留第一个严格号。 -/
theorem strict (k n : ℕ) : R (child k n) < (restricted k n).otp := by
  let Q := restricted k n
  let t : ClosedPoint k n := ⟨(child k n).val,le_rfl⟩
  letI : IsWellOrder (Domain Q) (edge Q) := Q.wo
  letI := R5TriProbe.order (child k n)
  let u := fun x : {x : BTBMS.Std // BTBMS.Std.lt x (child k n).val} =>
    (⟨x.val,le_of_lt (show x.val.val < A k (n+1) from x.property)⟩ : ClosedPoint k n)
  let f : pred (child k n).val ↪r Subrel (edge Q) (fun a => edge Q a (put t)) := {
    toFun := fun x => ⟨put (u x),(compare (u x) t).mpr x.property⟩
    inj' := by
      intro x y e
      have a : put (u x) = put (u y) := congrArg Subtype.val e
      have b := read_put (u x)
      rw [a,read_put] at b
      exact Subtype.ext (Subtype.ext (R4Validity.enc_injective (Option.some.inj b.symm)))
    map_rel_iff' := compare _ _ }
  exact (f.ordinal_type_le.trans_eq (type_subrel _ _)).trans_lt (typein_lt_type _ _)

theorem strict_full (k n : ℕ) : R (child k n) < (restricted k n).full.otp :=
  (strict k n).trans_le (restricted k n).bound

end
end R5HighUp
