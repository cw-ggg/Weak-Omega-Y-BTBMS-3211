import R5LowUnpack
import OmegaDomain

/-! 两种 Y 的输入检验与原生秩。1-Y 只作中间表示。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Low
open OmegaY.Normalization.Bridge
open OmegaY.Expansion.Dynamics (GeneratedExpr Expr)
open OneY.Numeric (GeneratedLt)
open Ordinal

local instance (s : List ℕ) : Decidable (ZeroY.Legal s) := by unfold ZeroY.Legal;infer_instance

def parseY (s : List ℕ) : Option ZeroY.Expr :=
  if h : ZeroY.Legal s then some ⟨s,h⟩ else none

def parseW : List ℕ → Option Expr
  | [] => some ⟨[],.inl rfl⟩
  | 1::t => if h : ∀ i ∈ t, 0 < i then some ⟨1::t,.inr ⟨t,rfl,h⟩⟩ else none
  | _ => none

theorem readY (s : ZeroY.Expr) : parseY s.values = some s := by
  rw [parseY,dif_pos s.legal]

theorem readW (s : Expr) : parseW s.val = some s := by
  obtain ⟨s,h⟩ := s
  rcases h with e|⟨t,e,w⟩
  · subst s;rfl
  subst s; simp [parseW];exact w

theorem typeY (y : Y) : typein GeneratedLt y = ry y.val := by
  exact (congrFun (IsWellFounded.rank_eq_typein GeneratedLt) y).symm.trans
    (OneY.Normalization.generated_order_rank y)

def weak (y : Y) : GeneratedExpr := ⟨(encode y.val).val,((in_interval _).mp (encode y.val).property).1⟩

theorem weak_rank (y : Y) : OmegaY.PTO.rho (weak y) = typein GeneratedLt y := by
  rw [← OmegaY.Normalization.generated_rank,typeY];exact encode_rank _

theorem roundtrip (y : Y) : omegaToY (weak y).val = some y.val := by
  apply (omegaToY_some _ _).mpr
  exact ⟨y.property,(encode_rank _).symm⟩
end R5Low
