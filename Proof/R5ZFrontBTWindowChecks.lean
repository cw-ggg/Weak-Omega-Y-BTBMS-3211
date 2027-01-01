import R5ZFrontBTWindow

/-! 3211 本身的加冠头。即使具备全部原生返回，也不能免去首槽次数条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFrontBTWindow
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZFrontBTGate R5ZZoneBTRun R5Z.Cantor
open R5ZRaisedBT (limitAt twice)
open R5ZStableBT (decodeHead)
open R5WReselectReview (point point_code)

def edge : Forest := .node [doubleRoot,[(1,.node [twice 2,bare 3])]]

theorem edge_value : decodeHead edge = point.val := by
  symm
  apply R4Validity.enc_injective
  rw [point_code]
  change WeakE.F = R4Validity.enc (.node [[],[(0,.node [[(1,.empty),(1,.empty)],[(2,.empty)]])]])
  simp only [R4Validity.enc_node,R4Validity.col,R4Validity.cell,List.map_cons,List.map_nil,R4Validity.enc_empty]
  rfl

theorem edge_shape : Shape edge ∧ Queries.Tagged Codec.forests (supportLeaves edge) := by
  refine ⟨⟨⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,?_,?_⟩,?_⟩
  · refine .keep rfl ?_ ?_ (.nil _ _)
    · intro e m;obtain rfl := List.mem_singleton.mp m;exact ⟨0,rfl⟩
    intro e m;obtain rfl := List.mem_singleton.mp m
    refine .keep rfl ?_ ?_ (.gap (p:=3) rfl ⟨2,rfl⟩ (by decide +kernel) (.nil _ _))
    · intro e m;simp [twice] at m;subst e;exact ⟨1,rfl⟩
    intro e m;simp [twice] at m;subst e;exact .nil _ _
  · intro x m
    rw [show names edge = [rootBT] by decide +kernel] at m
    obtain rfl := List.mem_singleton.mp m
    obtain ⟨x,k,_⟩ := R5ZBTAdmit.root_exists
    exact ⟨_,k.symm⟩
  rw [show supportLeaves edge = [] by decide +kernel];simp [Queries.Tagged]

theorem edge_returns : Provisional edge ∧ Deferred edge := by
  have a : IsStd (decodeHead edge) := edge_value.symm ▸ point.property
  exact ⟨⟨edge_shape.1,std_inL a,fun i l b r _ => (native_cut a i l b r).le⟩,
    fun i l b r _ => (native_cut a i l b r).le⟩

theorem beyond (n : ℕ) : limitAt n < decodeHead edge := by
  rw [edge_value]
  have h : (R5WEqualityWindow.term n).val < point.val := R5WEqualityWindow.earlier n
  rw [R5WEqualityWindow.forest] at h;exact h

theorem counterexample : Provisional edge ∧ Queries.Tagged Codec.forests (supportLeaves edge) ∧
    Deferred edge ∧ ¬ Window edge ∧ test edge = false ∧ ¬ RealHead edge := by
  have out : ¬ Window edge := (beyond _).not_gt
  refine ⟨edge_returns.1,edge_shape.2,edge_returns.2,out,by decide +kernel,?_⟩
  exact fun h => out ((permit_iff edge_returns.1 edge_shape.2).mp h).2
end R5ZFrontBTWindow
