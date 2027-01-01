import R5ZChainHZYSeed
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2800000
namespace R5ZChain.HZY.Roof
open R5ZChain.RankBridge R5Series.Figure
open R5Global.Layers hiding pair
open R5PointAnchor (child code)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open OmegaY.Expansion Dynamics
open OmegaY.PTO (rho)
open Ordinal
noncomputable section

theorem position {v : GeneratedExpr} {x : Cut} {n : ℕ} (e : pair n = raw v x) :
    R x = ELimit.level (R A) n := by
  induction n generalizing v x with
  | zero =>
    have m : A = x := Subtype.ext (Subtype.ext (congrArg Prod.snd e))
    rw [← m];rfl
  | succ n ih =>
    obtain ⟨u,z,t,y,f,g,w,_⟩ := family n
    obtain ⟨rfl,rfl⟩ := Nest.raw_inj (g.symm.trans e)
    rw [w.value,ih f];rfl

theorem at_child (n : ℕ) : R (child X n) = ELimit.level (R A) (n+1) := by
  obtain ⟨y,x,e,_⟩ := levels (n+1)
  have h := paired n;rw [e] at h
  have p : child X n = x := R5PointAnchor.code_inj (TBMSY.BTBMS.NER.Raw.Scope.cols_inj h)
  rw [p];exact position e

theorem value : R X = ELimit.roof (R A) := by
  rw [R5PointAnchor.rank_limit live]
  apply le_antisymm (Ordinal.iSup_le fun n => ((at_child n).trans_lt (ELimit.lower _ _)).le)
  apply Ordinal.iSup_le;intro n
  apply le_trans _ (Ordinal.le_iSup _ n)
  rw [at_child];exact (Eps.gt _).le

theorem base_lt : R A < R X := by rw [value];exact ELimit.lower _ 0

theorem double : ELimit.Double (R X) := by rw [value];exact ELimit.roofDouble _

theorem low_paths : ∃ v w : GeneratedExpr, v.val.val = [1,3,4,2,5,9] ∧ w.val.val = [1,3,4,3] := by
  obtain ⟨y,g,b⟩ := OmegaY.PTO.lower_to (front:=[1,3]) (last:=9) nine_word (by decide : 0 < 5) (by decide)
  obtain ⟨j,p⟩ := nine.property
  let u : GeneratedExpr := ⟨y,j,p.trans (.of_desc b)⟩
  have a : (OmegaY.PTO.child u 1).val.val = [1,3,4,7] := by
    apply next_eq_of_run;rw [show u.val.val = _ from g];cbv
  obtain ⟨z,f,h⟩ := OmegaY.PTO.lower_to (front:=[1,3,4]) (last:=7) a (by decide : 0 < 3) (by decide)
  obtain ⟨i,q⟩ := (OmegaY.PTO.child u 1).property
  let w : GeneratedExpr := ⟨z,i,q.trans (.of_desc h)⟩
  refine ⟨OmegaY.PTO.child w 1,w,?_,f⟩
  apply next_eq_of_run;rw [show w.val.val = _ from f];cbv

def upper := low_paths.choose
def high := low_paths.choose_spec.choose
theorem upper_word : upper.val.val = [1,3,4,2,5,9] := low_paths.choose_spec.choose_spec.1
theorem high_word : high.val.val = [1,3,4,3] := low_paths.choose_spec.choose_spec.2

theorem upper_le : R X ≤ rho upper := by
  rw [R5PointAnchor.rank_limit live];apply Ordinal.iSup_le;intro n
  obtain ⟨u,x,g,f,l⟩ := matched n
  obtain rfl : x = child X n := Subtype.ext (Subtype.ext f)
  rw [← l];apply le_of_lt;rw [compare,g,pair_word,upper_word]
  exact .cons (.cons (.cons (.cons (.cons (.rel (by decide : 8 < 9))))) )

theorem high_lt (d n : ℕ) : rho high < rho (branch d n) := by
  rw [compare,high_word,formula]
  cases d with
  | zero => exact .cons (.cons (.rel (show 4 < H 0 by decide)))
  | succ d => exact .cons (.rel (by omega : 3 < d+1+3))

theorem below : R X < rho high := upper_le.trans_lt (by rw [compare,upper_word,high_word];decide)

theorem under_D : R X < R D := by
  apply (R5TriProbe.compare _ _).mpr
  apply (R4Validity.lt_iff _ _).mp
  rw [double_eq,← code]
  have m : code X = .ofColumns (rootCols ++ [R5PointAnchor.bare 3]) := by
    apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj;rw [seed,TBMSY.Band.list_columns]
  rw [m,rootCols,code,A,baseX,Path.raw,R5ZCheck.Chain.encoded]
  simp only [doubleRaw,headD,R4Validity.enc_node,R4Validity.col,R4Validity.cell,
    R4Validity.enc_empty,List.map_cons,List.map_nil]
  unfold TBMS.Native.ExprLt;decide +kernel
end
end R5ZChain.HZY.Roof
