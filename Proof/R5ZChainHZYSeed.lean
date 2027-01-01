import R5ZChainHZYOrdinary
import R5ZChainHZYWindow

/-! 从双高头 D 出发，找到旧配对序列的共同上确界的普通地址。 -/
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
namespace R5ZChain.HZY.Roof
open R5ZChain.RankBridge R5Series.Figure
open R5Global.Layers hiding pair
open R5PointAnchor (child code duo bare)
open R5Series.Grid (dbl)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open OmegaY.PTO (rho)
noncomputable section

def trail : List ℕ := [0,2,0,1,1,0,0,0,2,1,1,0,1,0,0,0,0,1,1,1,0,0,1]
def X := Path.step D trail

def rootCols := (code A).columns ++ [duo,bare 3]

theorem seed : (code X).columns = rootCols ++ [bare 3] := by
  let f : BTBMS.Forest := .node [[],[headD],[(0,.empty),(0,.empty)],[(2,.empty)],[(2,.empty)]]
  have a : R5TriProbe.follow D.val.val trail = some f := by
    apply (R5TriProbe.decode D.val.property _).1
    rw [double_eq]
    simp only [doubleRaw,f,headD,R4Validity.enc_node,R4Validity.col,R4Validity.cell,
      R4Validity.enc_empty,List.map_cons,List.map_nil]
    decide +kernel
  have b : X.val.val = f := Option.some.inj ((Path.run D trail).symm.trans a)
  rw [code,b,rootCols,code,A,baseX,Path.raw,R5ZCheck.Chain.encoded]
  simp only [f,headD,R4Validity.enc_node,R4Validity.col,R4Validity.cell,
      R4Validity.enc_empty,List.map_cons,List.map_nil]
  rfl

theorem root_size : rootCols.length = 4 := by
  rw [rootCols,List.length_append,A,baseX,width_two];rfl

theorem repeated : R5Series.Grid.repeatable rootCols 2 (dbl 0 0) X := by
  apply R5Series.Grid.bare_repetition seed _ (by decide) (by decide)
  rw [rootCols,A,baseX,List.getElem?_append_right (width_two 0 1).le,width_two];rfl

theorem live : R5PointAnchor.Live (code X) := by
  refine ⟨.ofColumns rootCols,.nil,3,.nil,?_⟩
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [seed,TBMS.Native.Expr.columns,TBMSY.Band.list_columns];rfl

theorem copy (n : ℕ) : let cs := (code (child X n)).columns
    (code (child X (n+1))).columns = cs ++ [duo,bare (cs.length+1)] ∧ cs.length = 2+2*n+2 := by
  induction n with
  | zero =>
    have c : rootCols.drop 3 = [bare 3] := by
      rw [rootCols,A,baseX,List.drop_append, width_two,List.drop_eq_nil_of_le (by rw [width_two];decide)];rfl
    rw [repeated.2 0,repeated.1,root_size,R5Series.Grid.splice,c,List.map_cons,List.map_nil]
    exact ⟨by rw [Gate.Cycle.bare (by decide : 2 ≤ 2),List.append_assoc,root_size];rfl,root_size⟩
  | succ n ih =>
    obtain ⟨f,l⟩ := ih
    have h : 2 < (code (child X n)).columns.length := by omega
    have g := congrArg List.length f
    rw [List.length_append,List.length_cons,List.length_cons,List.length_nil] at g
    constructor
    · have e := repeated.2 (n+1)
      have d := repeated.2 n
      rw [root_size,show 4-2 = (2:ℕ) by decide,f] at e
      change _ = R5Series.Grid.splice _ (_ ++ [dbl 0 0,_]) _ _ at e
      rw [Gate.Cycle.splice (by decide) h] at e
      rw [root_size,show 4-2 = (2:ℕ) by decide] at d
      rw [← d] at e;rw [g];exact e
    omega

theorem paired (n : ℕ) : (code (child X n)).columns = cols (pair (n+1)) := by
  induction n with
  | zero =>
    have e : R5Series.Figure.width (pair 0) = 2 := width_two _ _
    rw [repeated.1,pair_succ,ELimit.cols,e];rfl
  | succ n ih => rw [(copy n).1,ih,pair_succ (n+1),ELimit.cols];rfl

theorem matched (n : ℕ) : R5Translator.EqualRank (pair (n+1)).1 (child X n).val.val := by
  have e := All.cols_inj (p:=([],(child X n).val.val)) (q:=pair (n+1)) (paired n)
  change (child X n).val.val = _ at e
  rw [e];exact level _
end
end R5ZChain.HZY.Roof
