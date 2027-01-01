import R5TranslatorSeeds
import BGInitial

/-! 普通 BTBMS 在 311 截止的闭段。将父号表的原生秩接到 3211 以下的全标准域秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Low
open R5WReselectReview R5TriProbe TBMSY.BTBMS TBMSY.BTBMS.Initial
open R4Validity (enc lt_iff enc_injective generated_of_std generated_iff)
open Ordinal
attribute [local instance] R5WEqualityWindow.orderF

def C : BTBMS.Forest := .node [[],[(0,.node [[(1,.empty),(0,.empty)]])]]

theorem code : enc C = cut := by
  simp only [C,R4Validity.enc_node,List.map_cons,List.map_nil,R4Validity.col,R4Validity.cell,R4Validity.enc_empty]
  rfl

theorem below_F : C < point.val := by
  apply (lt_iff _ _).mp
  rw [code,point_code]
  rfl

theorem within (x : BTBMS.Forest) : Within (enc x) ↔ BTBMS.IsStd x ∧ x ≤ C := by
  rw [Within,← code,lt_iff,← R4Validity.std_iff,enc_injective.eq_iff,le_iff_lt_or_eq]

noncomputable def read (b : Term) : Cut := by
  let h := (generated_iff _).mp b.property.1
  exact ⟨⟨h.choose,h.choose_spec.1⟩,lt_of_le_of_lt
    ((within _).mp (h.choose_spec.2.symm ▸ b.property)).2 below_F⟩

theorem read_eq (b : Term) : enc (read b).val.val = b.val :=
  ((generated_iff _).mp b.property.1).choose_spec.2

theorem read_le (b : Term) : (read b).val.val ≤ C :=
  ((within _).mp (by rw [read_eq];exact b.property)).2

theorem read_rank (b : Term) : typein before b = R (read b) := by
  apply TBMSY.Certified.position_unique before (fun a => R (read a)) _ _ b
  · intro x y
    rw [R5TriProbe.compare,← lt_iff,read_eq,read_eq];rfl
  intro x o h
  rw [R5TriProbe.position] at h
  obtain ⟨y,rfl⟩ := typein_surj below (h.trans (typein_lt_type below _))
  have l : y.val.val < (read x).val.val := (typein_lt_typein below).mp h
  let a : Term := ⟨enc y.val.val,(within _).mpr ⟨y.val.property,l.le.trans (read_le x)⟩⟩
  have e : read a = y := Subtype.ext (Subtype.ext (enc_injective (read_eq a)))
  exact ⟨a,by rw [e,R5TriProbe.position]⟩

theorem position {x : Cut} {b : Term} (h : enc x.val.val = b.val) : R x = typein before b := by
  have e : read b = x := Subtype.ext (Subtype.ext (enc_injective ((read_eq b).trans h.symm)))
  rw [read_rank,e]

theorem matrix {x : Cut} {m : TBMS.Native.StandardExpr}
    (h : toT (enc x.val.val) = some (.finite m.val)) :
    R x = typein TBMSY.OrderTypes.Prec m := by
  let b : Term := ⟨enc x.val.val,accepted_iff.mp ⟨_,h⟩⟩
  have e : toMatrix b = (⟨.finite m.val,m.property⟩ : TBMSY.Certified.Source) :=
    Subtype.ext (Option.some.inj ((parse_eq (NER.asParent (rooted b))).symm.trans h))
  rw [position (x:=x) (b:=b) rfl,(exact_positions b).2.1,e,TBMSY.Certified.source_position];rfl

end R5Low
