import R5LowInput

/-! 从普通 311 闭段读回弱词，证明每个输入的充要条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Low
open TBMSY.BTBMS TBMSY.BTBMS.Initial
open OmegaY.Normalization.Bridge (Y encode)
open R4Validity (enc)
open R5Translator (EqualRank)
open BTBMS (Forest)
variable {x : Forest} {s : List ℕ}

def toWeak (x : Forest) : Option (List ℕ) := do
  let w ← Data.byWord (Data.raw (enc x))
  let y ← parseY w
  return (encode y).val.val

def Domain (s : List ℕ) (x : Forest) := EqualRank s x ∧ x ≤ C

theorem wire_inj : Function.Injective Data.raw := by
  intro a b e
  exact Option.some.inj ((Data.unpack_iff.mpr e).symm.trans (Data.unpack_iff.mpr rfl))

theorem target (b : Term) : Data.byWord (Data.raw b.val) = some (toSequence b).val.val.values := by
  apply (NER.sequence_directions _ _).1.mpr
  exact ⟨rooted b,(toSequence b).val,rfl,rfl,(NER.exact_positions (rooted b)).2.2⟩

theorem image (b : Term) : Domain (weak (toSequence b).val).val.val (read b).val.val := by
  refine ⟨⟨weak (toSequence b).val,read b,rfl,rfl,?_⟩,read_le b⟩
  rw [weak_rank,← read_rank];exact (exact_positions b).2.2.symm

theorem success (b : Term) : toWeak (read b).val.val = some (weak (toSequence b).val).val.val := by
  rw [toWeak,read_eq,target]
  change (parseY (toSequence b).val.val.values).bind (fun a => some (encode a).val.val) = _
  rw [readY];rfl

theorem graph_back : toWeak x = some s ↔ Domain s x := by
  constructor
  · intro e
    obtain ⟨w,h,_⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨z,_,u,_,_⟩ := (NER.sequence_directions _ _).1.mp h
    let b := asTerm z
    have eq : (read b).val.val = x := R4Validity.enc_injective ((read_eq b).trans (wire_inj u))
    subst x
    exact Option.some.inj ((success b).symm.trans e) ▸ image b
  intro h
  have std : BTBMS.IsStd x := by
    obtain ⟨_,z,_,rfl,_⟩ := h.1
    exact z.val.property
  let b : Term := ⟨enc x,(within _).mpr ⟨std,h.2⟩⟩
  have eq : (read b).val.val = x := R4Validity.enc_injective (read_eq b)
  exact (congrArg toWeak eq.symm).trans ((success b).trans
    (congrArg some (((image b).1.identify h.1).mpr eq)))

end R5Low
