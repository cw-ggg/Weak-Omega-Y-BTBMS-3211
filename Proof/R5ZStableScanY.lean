import R5ZStableScanYTower
import R5ZStableScanYDescent
import R5ZStableScanYPaid
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
namespace R5ZStableScanY
open R5Z R5ZHeadWF R5ZStableY R5ZTipStruct R5ZZoneYRun
open R5ZRenameBT (least)
open BTBMS (Forest)
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics

/-- 原生扫描到压头调用，再经真实最小头换侧，反向读回所读原树。 -/
theorem roundtrip (r : Y → Option Forest) (q : Forest → Option Y) :
    yFace.Fin sample ∧ stable sample = true ∧
    (∃ s : Expr, s.val = fullHead sample ∧ Failure.Local (code s) 2 ∧ Correct s 3 branch) ∧
    (read sample).bind (resolveTrees yCodec bCodec (go r) sample 4) =
      some ([([4],least)],[ordinary]) ∧
    forest bCodec yCodec (back q) 0 4 [ordinary] = some ([(least,[4])],[branch]) ∧
    read sample = some [branch] ∧ yFace.Fin [4] ∧ [4] < sample ∧ [4].length < sample.length ∧
    (R5ZTipStruct.scan yCodec.leaves 5).tree branch = yCodec.headLeaves sample ∧
    yCodec.headLeaves sample = [] ∧ (R5ZTipStruct.scan bCodec.leaves 5).tree ordinary = [] := by
  obtain ⟨f,h⟩ := test_head
  obtain ⟨a,b⟩ := swap r q
  obtain ⟨_,k,l,z⟩ := (descent f h actual a).2 _ List.mem_cons_self
  refine ⟨f,h,?_,by rw [actual];exact a,b,actual,k,l,z,rfl,rfl,rfl⟩
  obtain ⟨s,e,_,u,c⟩ := scan f h actual
  obtain ⟨t,g,_,_,_,w,y,_⟩ := first f h
  obtain rfl := Subtype.ext (g.trans e.symm)
  obtain ⟨xs,p⟩ := List.head?_eq_some_iff.mp w
  rw [←y,p] at c
  cases c with
  | cons left _ => exact ⟨t,e,u,left⟩

/-- 严格大才弹出，等价件保留；换父不弹出。 -/
theorem stack_test :
    group Prod.fst (fun a b : ℕ × ℕ => decide (a.2 < b.2))
      [(2,1),(1,3),(1,2),(1,3),(0,9)] = [(2,1),(1,3),(1,3),(0,9)] := by decide +kernel
end R5ZStableScanY
