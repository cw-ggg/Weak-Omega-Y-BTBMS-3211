import R5ZOYSeam
import R5ZOYReturn
import R5ZOYTrace
import R5ZOYCommute
import R5ZOYPrivate
import R5Translator

/-! 严格记录与上游逐项等秩接口。 -/
namespace R5Z.OY
open OmegaY.Normalization.Scale
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr)
open R5Translator (EqualRank)

/-- 位宽不可省，末位空列也占一位。 -/
def SameRecords (s t : Expr) : Prop :=
  len s = len t ∧ ∀ i, i < len s → RecAt (col (code s) i) = RecAt (col (code t) i)

theorem sameRecords_iff {s t : Expr} : SameRecords s t ↔ s = t := by
  refine ⟨fun ⟨w,u⟩ => ?_,fun e => by subst t; exact ⟨rfl,fun _ _ => rfl⟩⟩
  have step : ∀ i, i ≤ len s → (code s).Same (code t) i := by
    intro i
    induction i with
    | zero => exact fun _ ⦃_ _ _⦄ h => (Nat.not_lt_zero _ h).elim
    | succ i ih =>
      intro l
      have r := ih (Nat.le_of_succ_le l)
      have e := records_injective ((code s).fits i) (r.symm.fits le_rfl ((code t).fits i)) (u i l)
      exact r.column fun ⦃_ _⦄ _ => by rw [e]
  exact code_injective ((step _ le_rfl).eq (code_n s) ((code_n t).trans w.symm))

/-- 当 BT 已知在指定域内，逐项等秩可等价地以唯一对应词的记录表表达。
    此处的同构只用于规格，不能替代实表反写。 -/
theorem rank_iff_records (s : Expr) (b : R5WReselectReview.Cut) :
    EqualRank s.val b.val.val ↔ SameRecords s (R5WEquality.iso.symm b).val := by
  rw [sameRecords_iff]
  constructor
  · rintro ⟨x,y,h,g,t⟩
    have eq : y = b := Subtype.ext (Subtype.ext g)
    have w := (R5Series.image R5WEquality.iso t).trans eq
    rw [← w,RelIso.symm_apply_apply]
    exact Subtype.ext h.symm
  intro e
  refine ⟨R5WEquality.iso.symm b,b,congrArg Subtype.val e.symm,rfl,?_⟩
  have v := R5HighIntegrate.rank R5WEquality.iso (R5WEquality.iso.symm b)
  rw [RelIso.apply_symm_apply] at v
  exact v.symm

/-- 在上游已计算的参数族中，用原生记录检查等秩，无须求同构值。 -/
theorem program_records (s : Expr) (a : R5Series.Program.Key) :
    EqualRank s.val (R5Series.Program.ordinary a) ↔ SameRecords s (R5Series.Program.Y a).val := by
  rw [← R5Series.Program.ordinary_val,rank_iff_records,
    ← R5Series.image R5WEquality.iso (R5Series.Program.ranks a),RelIso.symm_apply_apply]

theorem single_records (s : Expr) (K : ℕ) (a : Option ℕ) :
    EqualRank s.val (R5Series.Single.ordinary K a) ↔ SameRecords s (R5Series.Single.y K a).val := by
  rw [← R5Series.Single.b_eq,rank_iff_records,
    ← R5Series.image R5WEquality.iso (R5Series.Single.rank_pair K a),RelIso.symm_apply_apply]

end R5Z.OY
