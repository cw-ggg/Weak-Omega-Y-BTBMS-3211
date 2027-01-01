import R5ZBasePoint
/-! Transport genuine paths, starting only after the two systems have the same low rows. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Base
open OmegaY OmegaY.Expansion OmegaY.Expansion.Dynamics
open OmegaY.Normalization.Bridge
open OneY.Numeric (GeneratedLt ExpansionPath generated_exprLt_iff path_of_strictDescent)
open TBMSY.OrderTypes (peak)
open TBMSY.MainOrigin (a b)

theorem copy {x : Expr} {y : ZeroY.Expr} (k : KeyDimension x 1)
    (h : ExpansionPath (OmegaY.Normalization.Bridge.read x) y) :
    ∃ z : Expr, Dynamics.Path x z ∧ OmegaY.Normalization.Bridge.read z = y := by
  induction h with
  | refl => exact ⟨x,.refl _,rfl⟩
  | @tail u h n ih =>
    obtain ⟨z,t,rfl⟩ := ih
    exact ⟨Dynamics.next z n,t.trans (.single z n),ZeroY.Expr.ext (Normalization.Low.low_shared x k z t n)⟩

theorem baseOne : OneY.Numeric.Generated b := by
  have h := ExpansionPath.single (ZeroY.Expr.seed 3) 2
  rw [TBMSY.MainOrigin.first] at h
  have p : ExpansionPath a b := TBMSY.Digits.counted_step (s:=a) (t:=b) (d:=2) rfl rfl
    (TBMSY.MainOrigin.common_prefix rfl) (by decide)
  exact ⟨3,h.trans p⟩

theorem on_path (y : Y) (p : ExpansionPath b y.val) : (R5Low.weak y).val.val = y.val.values := by
  obtain ⟨x,g,e⟩ := base
  have m : Dynamics.Lex x (seed 2) := by
    change x.val < [1,4]
    rw [e];decide
  have k := (small_standard x g).mpr m
  have z : OmegaY.Normalization.Bridge.read x = b := ZeroY.Expr.ext e
  rw [← z] at p
  obtain ⟨v,h,q⟩ := copy k p
  obtain ⟨n,t⟩ := g
  have gv : Generated v := ⟨n,t.trans h⟩
  let i : Initial := ⟨v,(in_interval v).mpr ⟨gv,(small_standard v gv).mp (h.key_dimension k)⟩⟩
  have eq : encode y.val = i := by
    rw [encode_eq,toOmega_iff,← q]
    exact (low_rank v (h.key_dimension k)).symm
  change (encode y.val).val.val = _
  rw [eq,← q];rfl

theorem identical (y : TBMSY.Certified.Target) :
    (R5Low.weak y.val).val.val = y.val.val.values := by
  apply on_path
  have hp : GeneratedLt peak ⟨b,baseOne⟩ := by
    change ZeroY.SeqLt [1,3,4,2,5,8,10] [1,3,5]
    exact .tail 1 (.tail 3 (.head (by decide)))
  have h : GeneratedLt y.val ⟨b,baseOne⟩ := by
    rcases y.property with l|e
    · exact (_root_.trans l hp)
    · exact e.symm ▸ hp
  exact path_of_strictDescent ((generated_exprLt_iff OneY.Normalization.wf y.val ⟨b,baseOne⟩).mp h)

end R5Z.Base
