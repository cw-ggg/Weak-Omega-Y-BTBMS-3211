import R5ZLowWord
/-! Exact native test for the low interval used for the independent comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Base
open R5Low
open R5Translator (EqualRank)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
open TBMSY.BTBMS.Initial (endpoint toSequence exact_positions)
open TBMSY.OrderTypes (peak)
open BTBMS (Forest)

def last : List ℕ := [1,3,4,2,5,8,10]

theorem atC : (R5Low.read endpoint).val.val = C :=
  R4Validity.enc_injective ((read_eq endpoint).trans code.symm)

theorem atY : (R5Low.weak peak).val.val = last :=
  (identical ⟨peak,Or.inr rfl⟩).trans TBMSY.Certified.endpoint.1

theorem mark : EqualRank last C := by
  refine ⟨weak peak,R5Low.read endpoint,atY,atC,?_⟩
  rw [weak_rank,← read_rank,TBMSY.BTBMS.Initial.strict_type]
  exact TBMSY.Certified.endpoint.2.2.2

theorem comparison {s t : List ℕ} {x y : Forest} (p : EqualRank s x) (q : EqualRank t y) :
    s ≤ t ↔ x ≤ y := by
  obtain ⟨v,b,rfl,rfl,k⟩ := p
  obtain ⟨u,c,rfl,rfl,r⟩ := q
  rw [← R5Global.le,k,r,← not_lt,← not_lt,R5TriProbe.compare]

theorem interval {s : List ℕ} {x : Forest} :
    run.toOrdinary s = some x ↔ EqualRank s x ∧ s ≤ last := by
  change toOrdinary s = some x ↔ _
  rw [graph, Domain]
  exact ⟨fun h => ⟨h.1,(comparison h.1 mark).mpr h.2⟩,
    fun h => ⟨h.1,(comparison h.1 mark).mp h.2⟩⟩

theorem all_weak (s : List ℕ) :
    (∃ x, run.toOrdinary s = some x) ↔ (∃ y : GeneratedExpr, y.val.val = s) ∧ s ≤ last := by
  simp only [interval]
  constructor
  · rintro ⟨_,⟨y,b,e,_⟩,l⟩
    exact ⟨⟨y,e⟩,l⟩
  rintro ⟨⟨y,rfl⟩,l⟩
  exact ⟨(R5WEquality.iso y).val.val,⟨y,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso y).symm⟩,l⟩

theorem wire (x : Forest) :
    R5Low.toWeak x = TBMSY.BTBMS.Data.byWord (TBMSY.BTBMS.Data.raw (R4Validity.enc x)) := by
  cases h : TBMSY.BTBMS.Data.byWord (TBMSY.BTBMS.Data.raw (R4Validity.enc x)) with
  | none => simp [R5Low.toWeak,h]
  | some w =>
    obtain ⟨z,_,u,_,_⟩ := (TBMSY.BTBMS.NER.sequence_directions _ _).1.mp h
    let b := TBMSY.BTBMS.Initial.asTerm z
    have eq : (R5Low.read b).val.val = x := R4Validity.enc_injective ((read_eq b).trans (wire_inj u))
    subst x
    rw [success,identical (toSequence b)]
    rw [read_eq] at h
    exact (target b).symm.trans h

end R5Z.Base
