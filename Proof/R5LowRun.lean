import R5LowReader

/-! 两个方向均从单侧原始输入起步，精确覆盖普通 311 的闭初段。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Low
open TBMSY.BTBMS TBMSY.BTBMS.Initial
open OmegaY.Normalization.Bridge (omegaToY)
open R4Validity (enc)
open BTBMS (Forest)
variable {x : Forest} {s : List ℕ}

def candidate (s : List ℕ) : Option Forest := do
  let v ← parseW s
  let y ← omegaToY v
  let bs ← Data.yb y.values
  let a ← Data.unpack bs
  return unpack a

theorem target_back (b : Term) : Data.yb (toSequence b).val.val.values = some (Data.raw b.val) :=
  (NER.sequence_directions _ _).2.mpr ((NER.sequence_directions _ _).1.mp (target b))

theorem candidate_ok (b : Term) : candidate (weak (toSequence b).val).val.val = some (read b).val.val := by
  rw [candidate,readW]
  simp only [bind,Option.bind,roundtrip,target_back,Data.unpack_iff.mpr (rfl : Data.raw b.val = Data.raw b.val)]
  change some (unpack b.val) = _
  rw [← read_eq b,recover]

theorem candidate_of (e : toWeak x = some s) : candidate s = some x := by
  obtain ⟨⟨_,z,_,rfl,_⟩,l⟩ := graph_back.mp e
  let b : Term := ⟨enc z.val.val,(within _).mpr ⟨z.val.property,l⟩⟩
  have eq : (read b).val.val = z.val.val := R4Validity.enc_injective (read_eq b)
  have t := success b
  rw [eq,e] at t
  rw [Option.some.inj t,candidate_ok,eq]

def toOrdinary (s : List ℕ) : Option Forest :=
  (candidate s).bind fun x => if toWeak x = some s then some x else none

theorem inverse : toOrdinary s = some x ↔ toWeak x = some s := by
  rw [toOrdinary,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨y,_,h⟩
    split at h
    · obtain rfl := Option.some.inj h;assumption
    contradiction
  exact fun e => ⟨x,candidate_of e,if_pos e⟩

theorem graph : toOrdinary s = some x ↔ Domain s x := inverse.trans graph_back

def run : R5Translator.Translation where
  toOrdinary := toOrdinary
  toWeak := toWeak
  inverse _ _ := inverse
  sound h := (graph.mp h).1

theorem ordinary (x : Forest) : (∃ s, run.toWeak x = some s) ↔ BTBMS.IsStd x ∧ x ≤ C := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨⟨_,z,_,rfl,_⟩,l⟩ := graph_back.mp h
    exact ⟨z.val.property,l⟩
  intro h
  let b : Term := ⟨enc x,(within _).mpr h⟩
  have eq : (read b).val.val = x := R4Validity.enc_injective (read_eq b)
  exact ⟨_,(congrArg toWeak eq.symm).trans (success b)⟩
end R5Low
