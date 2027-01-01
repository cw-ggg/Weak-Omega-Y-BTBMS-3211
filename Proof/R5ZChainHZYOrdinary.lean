import R5ZChainHZYShared

/-! HZY 的 C，zball 的两枚外名，以及普通 U 的第三支。 -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace R5ZChain.HZY
open R5Global.Layers
open R5WEqualityWindow (atTerm)
open R5PointAnchor (child)
open R5TriProbe (R follow)
open R5WReselectReview (Cut)
open R5ZChain.RankBridge
open TBMSY.BTBMS.NER
noncomputable section
abbrev U := atTerm 0
abbrev K := ordinary 0 0
abbrev A := baseX

def headD : ℕ × BTBMS.Forest := (0,.node [[(1,.empty),(0,.empty)]])
def doubleRaw : BTBMS.Forest := .node [[],[headD,headD]]
def capRaw : BTBMS.Forest := .node [[],[headD,headD,(0,.empty)]]
def route : List ℕ := [2,1,0,0,2,1,1,1,0,0,2,0]
def C := Path.step U route
def D := child C 1

theorem cap_path : follow U.val.val route = some capRaw := by
  apply (R5TriProbe.decode U.val.property _).1
  rw [Path.exact_term]
  simp only [R5ZCheck.Chain.encoded,capRaw,headD,R4Validity.enc_node,R4Validity.col,
    R4Validity.cell,R4Validity.enc_empty,List.map_cons,List.map_nil]
  decide +kernel

theorem cap_eq : C.val.val = capRaw := Option.some.inj ((Path.run U route).symm.trans cap_path)

theorem double_eq : D.val.val = doubleRaw := by
  apply R4Validity.enc_injective
  apply R5PointAnchor.next_code
  rw [R5PointAnchor.code,cap_eq]
  simp only [capRaw,doubleRaw,headD,R4Validity.enc_node,R4Validity.col,
    R4Validity.cell,R4Validity.enc_empty,List.map_cons,List.map_nil]
  decide +kernel

theorem K_zero : child K 0 = A := by
  apply R5PointAnchor.code_inj
  apply R5PointAnchor.next_code
  rw [R5PointAnchor.code,R5PointAnchor.code,A,baseX,Path.raw,Path.raw]
  simp only [R5ZCheck.Chain.encoded]
  decide +kernel

theorem cap_lt_first : R C < R (child K 1) := by
  apply (R5TriProbe.compare _ _).mpr
  apply (R4Validity.lt_iff _ _).mp
  have h : R5PointAnchor.code (child K 1) = R4Validity.enc (.node [[],[(0,.node
      [[(1,.empty),(0,.node [[(2,.empty)],[(3,.node [[(4,.empty),(3,.empty)]])]])]])]]) := by
    apply R5PointAnchor.next_code
    rw [R5PointAnchor.code,Path.raw]
    simp only [R5ZCheck.Chain.encoded,R4Validity.enc_node,R4Validity.col,
    R4Validity.cell,R4Validity.enc_empty,List.map_cons,List.map_nil]
    decide +kernel
  rw [cap_eq,← R5PointAnchor.code,h]
  unfold TBMS.Native.ExprLt
  simp only [capRaw,headD,R4Validity.enc_node,R4Validity.col,R4Validity.cell,R4Validity.enc_empty,List.map_cons,List.map_nil]
  decide +kernel

theorem K_live : R5PointAnchor.Live (R5PointAnchor.code K) := Path.active (Path.raw 0 2)

theorem order : R A < R D ∧ R D < R C ∧ R C < R (child K 1) ∧ R (child K 1) < R K ∧ R K < R U := by
  refine ⟨?_,?_,cap_lt_first,R5PointAnchor.smaller (x:=K) (by
      rw [R5PointAnchor.code,Path.raw,R5ZCheck.Chain.encoded];simp [KCheck.UnderK.Second.wrap]) 1,ord_below 0 0⟩
  · rw [R5TriProbe.compare,A,baseX,Path.raw,double_eq];decide +kernel
  rw [R5TriProbe.compare,double_eq,cap_eq];decide +kernel
end
end R5ZChain.HZY
