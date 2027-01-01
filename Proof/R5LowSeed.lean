import R5LowCut
import OmegaAnchor
import OmegaDomain

/-! [1,3] 与 32110110 的保秩对应。普通侧先读为 TBMS 的第二个种子。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace R5Low
open R5TriProbe TBMSY.BTBMS
open OmegaY.Normalization.Bridge
open OmegaY.PTO (root rho)

open TBMS.Native TBMSY.BTParents

theorem one_power : power one = tower 1 := by
  change TBMSY.Rapid.normalize (insert one) = tower 1
  have h : insert one = tower 1 := by decide +kernel
  rw [h,TBMSY.Rapid.same_normalize,TBMSY.Machine.canonical (TBMSY.Shift.generated (TBMSY.Principal.level_std 1)),
    TBMSY.Machine.fixed (TBMSY.Principal.level_std 1)]

theorem one_read : decode one = some one := by
  apply decode_iff.mpr
  have a : write one = one := by decide +kernel
  have t : Address (write one) one := write_spec (TBMSY.Principal.level_std 0)
  rw [a] at t; exact t

theorem written : write (tower 2) = tower 2 := by decide +kernel

theorem depth : toT (R4Validity.enc (L 0)) = some (.finite TBMSY.Finite.root.val) := by
  simp only [L,pairs,List.replicate_zero,List.nil_append,R4Validity.enc_node,List.map_cons,
    List.map_nil,R4Validity.col,R4Validity.cell,R4Validity.enc_empty]
  rw [at_finite,read_iff]
  refine ⟨write (tower 2),?_,write_spec TBMSY.Finite.root.property⟩
  rw [written]
  change localize 0 (.snoc one (.snoc .nil 1 (.snoc .nil (.snoc .nil 2 .nil)))) = some (tower 2)
  have a : localize 2 (.snoc .nil (.snoc .nil 2 .nil)) = some one := by rfl
  have u : localize 0 one = some one := by rfl
  rw [localize,u,Option.bind_some]
  change (parseCells 0 2 (.snoc .nil 1 (.snoc .nil (.snoc .nil 2 .nil)))).bind (fun c => some (Expr.snoc one c)) = _
  rw [parseCells,if_neg (by decide),parseCells,Option.bind_some,a,Option.bind_some]
  rw [one_read,Option.bind_some,one_power];rfl

theorem first : rho (root 1) = R (node 0) := by
  have h : OmegaY.Expansion.Dynamics.Desc (root 1).val (OmegaY.Expansion.Dynamics.seed 2) :=
    (in_interval _).mpr ⟨(root 1).property,.cons (.rel (by decide : 3 < 4))⟩
  have e := low_rank (root 1).val (small ⟨_,h⟩)
  rw [← OmegaY.Normalization.generated_rank,← e,matrix (x:=node 0) (m:=TBMSY.Finite.root) depth]
  change TBMSY.Coordinate.height TBMSY.Flat.y13 = _
  rw [← TBMSY.Finite.omega_eq]
  exact congrFun (IsWellFounded.rank_eq_typein TBMSY.OrderTypes.Prec) _

theorem pair : R5Translator.EqualRank [1,3] (L 0) := ⟨root 1,node 0,rfl,rfl,first⟩

theorem missing : R5Translator.unified.toOrdinary [1,3] = none ∧
    R5Translator.unified.toWeak (L 0) = none :=
  R5Translator.Integration.excluded (y:=root 1) (b:=node 0) R5Translator.Integration.first_missing first
end R5Low
