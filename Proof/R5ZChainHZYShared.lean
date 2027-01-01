import R5ZChainRankBridge
import R5ZChainBlock
import OmegaTranslate

/-! 两条原生规则在共同标准点 139 及其整棵展开树上逐字相同。 -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
namespace R5ZChain.HZY
open OmegaY.Expansion Dynamics OmegaY.Normalization
open OmegaY.PTO (child root rho before_iff)
noncomputable section

theorem weak_four : (child (root 2) 2).val.val = [1,3,10] := by
  apply next_eq_of_run
  change expand [1,4] 2 = .ok [1,3,10]
  cbv

theorem one_four : (OneY.Numeric.expand (ZeroY.Expr.seed 3) 2).values = [1,3,9] := by
  decide +kernel

theorem nine_exists : ∃ t : GeneratedExpr, t.val.val = [1,3,9] := by
  obtain ⟨v,e,d⟩ := OmegaY.PTO.lower_to (s:=(child (root 2) 2).val) (front:=[1,3])
    (last:=10) weak_four (by decide : 0 < 9) (by decide)
  obtain ⟨j,h⟩ := (child (root 2) 2).property
  exact ⟨⟨v,j,h.trans (.of_desc d)⟩,e⟩

def nine := nine_exists.choose

theorem nine_word : nine.val.val = [1,3,9] := nine_exists.choose_spec

theorem nine_one : OneY.Numeric.Generated (Bridge.read nine.val) := by
  have e : Bridge.read nine.val = OneY.Numeric.expand (ZeroY.Expr.seed 3) 2 :=
    ZeroY.Expr.ext (nine_word.trans one_four.symm)
  rw [e];exact ⟨3,.single _ _⟩

theorem shared_path {s t : Dynamics.Expr} (u : Bridge.Shared s) (a : Dynamics.Path s t) :
    OneY.Numeric.ExpansionPath (Bridge.read s) (Bridge.read t) := by
  induction a with
  | refl => exact .refl _
  | @tail v h i _ ih =>
    rw [show Bridge.read (Dynamics.next v i) = OneY.Numeric.expand (Bridge.read v) i from
      ZeroY.Expr.ext (u v h i)]
    exact ih.tail i

structure Common (v : GeneratedExpr) : Prop where
  generated : OneY.Numeric.Generated (Bridge.read v.val)
  steps : Bridge.Shared v.val
  rank : Bridge.ry (Bridge.read v.val) = rho v
  index : Ordinal.typein OneY.Numeric.GeneratedLt ⟨Bridge.read v.val,generated⟩ = rho v
  encode : (Bridge.encode (Bridge.read v.val)).val = v.val

theorem shared {v : GeneratedExpr} (e : v.val.val ≤ [1,3,9]) : Common v := by
  have k : KeyDimension nine.val 1 := (Bridge.small_standard _ nine.property).mpr (by
    change nine.val.val < [1,4];rw [nine_word];decide)
  have h : Dynamics.Path nine.val v.val := by
    rw [← nine_word] at e
    rcases e.eq_or_lt with l|l
    · rw [show v.val = nine.val from Subtype.ext l];exact .refl _
    exact .of_desc ((before_iff v nine).mp l)
  obtain ⟨j,m⟩ := nine_one
  have g : OneY.Numeric.Generated (Bridge.read v.val) :=
    ⟨j,m.trans (shared_path (Low.low_shared _ k) h)⟩
  have s := Low.low_shared _ (h.key_dimension k)
  have r := (Bridge.shared_rank v.val s).trans (generated_rank v)
  refine ⟨g,s,r,(Bridge.y_pos ⟨_,g⟩).trans r,?_⟩
  rw [Bridge.encode_eq,← Bridge.shared_normal _ s];exact (fixed _).mpr v.property

theorem throughout {v : GeneratedExpr} (h : rho v ≤ rho (native 0)) : Common v := by
  apply shared
  have p : (native 0).val.val < [1,3,9] := by change [1,3,8,9,2,5,13,21,25] < _;decide
  exact (le_of_not_gt fun k => h.not_gt ((compare _ _).mpr k)).trans p.le

theorem branch_same (n : ℕ) : Common (branch 0 n) := throughout (OmegaY.PTO.child_lt _
  (by change [1,3,8,9,2,5,13,21,25] ≠ [];decide) n).le

theorem candidate_same (n : ℕ) : Common (smallNode n) := throughout (by
  rw [← small_limit];exact Ordinal.le_iSup _ n)
end
end R5ZChain.HZY
