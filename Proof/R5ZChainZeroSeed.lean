import R5ZChainZeroMatch
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain.HZY.Zero
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5WReselectReview (Cut)
open R5PointAnchor (child)
open R5TriProbe (R)
open R5Global.Layers Ordinal
open scoped Ordinal
noncomputable section
local notation "B" => R5Series.board
local notation "F" => R5PointAnchor.code
local notation "ch" => OmegaY.PTO.child
variable {a h : ℕ} {v t : GeneratedExpr} {x y : Cut}

open OmegaY.Expansion Dynamics
open R5PointAnchor (duo bare)
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000

theorem reach : Roof.Reached (Roof.base ++ [4,5,6]) := by
  have c : Roof.Reached [1,3,4,2,5,8,11] := ⟨ch Roof.upper 2,next_eq_of_run (by rw [Roof.upper_word];exact Roof.step1)⟩
  have d := Roof.small c (w:=Roof.base) (k:=1) (m:=15) (t:=[20]) Roof.step2 (by decide : 0 < 5) (by decide)
  have e := Roof.small d (w:=Roof.base ++ [4]) (k:=1) (m:=9) (t:=[14,18]) (by simp only [Roof.base,List.cons_append,List.nil_append];exact Roof.step3) (by decide : 0 < 6) (by decide)
  exact Roof.small e (w:=Roof.base ++ [4,5]) (k:=1) (m:=8) (t:=[11,13,7]) (by simp only [Roof.base,List.cons_append,List.nil_append];exact Roof.step4) (by decide : 0 < 6) (by decide)

def Y := reach.choose

theorem word : Y.val.val = Roof.base ++ [4,5,6] := reach.choose_spec

def trail := Roof.trail.take 22
def X := R5ZChain.Path.step D trail

theorem seed : (F X).columns = Roof.rootCols ++ [R5PointAnchor.bare 4] := by
  let f : BTBMS.Forest := .node [[],[headD],[(0,.empty),(0,.empty)],[(2,.empty)],[(3,.empty)]]
  have a : R5TriProbe.follow D.val.val trail = some f := by
    apply (R5TriProbe.decode D.val.property _).1
    rw [double_eq]
    simp only [doubleRaw,f,headD,R4Validity.enc_node,R4Validity.col,R4Validity.cell,
      R4Validity.enc_empty,List.map_cons,List.map_nil]
    decide +kernel
  have b : X.val.val = f := Option.some.inj ((R5ZChain.Path.run D trail).symm.trans a)
  rw [R5PointAnchor.code,b,Roof.rootCols,R5PointAnchor.code,A,RankBridge.baseX,R5ZChain.Path.raw,R5ZCheck.Chain.encoded]
  simp only [f,headD,R4Validity.enc_node,R4Validity.col,R4Validity.cell,
    R4Validity.enc_empty,List.map_cons,List.map_nil]
  rfl

theorem sizeY : (B Y).n = 10 := by rw [R5Series.board,code_n,len,word];rfl

theorem peakY : (B Y).Peak 9 G 8 ∧ (B Y).Peak 8 G 7 := by
  have m : R5Global.Atom Y.val.val := by rw [word,R5Global.Atom];decide
  have link := R5Global.atom_link (s:=Y) m
  have f := link (by decide : 0 < 8) (by rw [sizeY];decide)
  have g := link (by decide : 0 < 7) (by rw [sizeY];decide)
  let s := Dynamics.take Y.val 8
  let u := Dynamics.take Y.val 7
  have r : len s = 8 := by change (Y.val.val.take 8).length = _;rw [word];rfl
  have t : len u = 7 := by change (Y.val.val.take 7).length = _;rw [word];rfl
  have a : 0 < len s := by omega
  have b : 0 < len u := by omega
  have k : OmegaY.Normalization.Scale.snoc s a 4 = Dynamics.take Y.val 9 := by
    apply Subtype.ext;change Y.val.val.take 8 ++ [5] = Y.val.val.take 9;rw [word];rfl
  have j : OmegaY.Normalization.Scale.snoc u b 3 = s := by
    apply Subtype.ext;change Y.val.val.take 7 ++ [4] = Y.val.val.take 8;rw [word];rfl
  have q : 0 < len (OmegaY.Normalization.Scale.snoc s a 4) := by rw [snoc_len];omega
  have h : OmegaY.Normalization.Scale.snoc (OmegaY.Normalization.Scale.snoc s a 4) q 5 = Y.val := by
    apply Subtype.ext;change Y.val.val.take 8 ++ [5] ++ [6] = Y.val.val;rw [word];rfl
  constructor
  · have z := twin_peak a 4 q (by rw [k,code_take,r];exact take_bit.mpr ⟨by decide,f⟩)
    rw [h,snoc_len,r] at z;exact z
  have d := twin_peak b 3 (by rw [j];exact a) (by rw [j,t,show code s = _ from code_take _ _];exact take_bit.mpr ⟨by decide,g⟩)
  simp only [j,show 3+1=4 from rfl,k,code_take,r,t] at d
  exact ⟨(take_bit.mp d.bit).2,fun e => d.high (take_bit.mpr ⟨by decide,e⟩)⟩
end
end R5ZChain.HZY.Zero
