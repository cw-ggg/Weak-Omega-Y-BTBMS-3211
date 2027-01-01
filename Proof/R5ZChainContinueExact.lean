import R5ZChainContinueBase

/-! 第六列为底祖先使每一后续数字至少为九。标准点上恢复绝对秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainContinue
open OmegaY.Normalization Scale Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5ZChain (fee pieces Law actual_fee pieces_iff successive)
open Ordinal
open scoped Ordinal
variable {T : Table} {v : GeneratedExpr} {i : ℕ}

theorem Base.same (o : Base T) : T.Same source 8 := by
  rw [← o.head];exact (take_same _ _).symm

theorem Base.size (o : Base T) : 8 ≤ T.n := by
  have r := congrArg Table.n o.head
  rw [take_n,show source.n = 8 from Zero.root.1] at r;omega

theorem Base.words (o : Base (board v)) :
    v.val.val = R5ZChain.RankBridge.head 0 ++ v.val.val.drop 8 ∧ ∀ x ∈ v.val.val.drop 8, 4 < x := by
  have e : OmegaY.Expansion.Dynamics.take v.val 8 = (R5ZChain.branch 0 0).val := by
    apply code_injective;rw [code_take];exact o.head
  have f : v.val.val.take 8 = Z := (congrArg Subtype.val e).trans zero_words.1
  constructor
  · nth_rw 1 [← List.take_append_drop 8 v.val.val];rw [f];rfl
  intro x k
  obtain ⟨j,h,rfl⟩ := List.mem_drop_iff_getElem.mp k
  have m : 8+j < (board v).n := by rw [board,code_n,len];omega
  obtain ⟨W,w⟩ := R5ZChain.supply (board v) (board v).n
  have b := w.same o.same.symm o.size
  have p : fee W (col source 5) + 1 = 5 := actual_fee (s:=(R5ZChain.branch 0 0).val)
    (by decide) (by rw [len,zero_words.1];decide) (by rw [zero_words.1];rfl) b (by decide)
  have q : fee W (col source 6) + 1 = 13 := actual_fee (s:=(R5ZChain.branch 0 0).val)
    (by decide) (by rw [len,zero_words.1];decide) (by rw [zero_words.1];rfl) b (by decide)
  have u : source G 5 6 := by rw [← original];exact Blocks.near 0 0 5 (by decide) (by rw [Blocks.shape];decide)
  have z : W (G,6) = 8 := by
    have r : fee W (col source 6) = fee W (col source 5) + W (G,6) := successive b (by decide : 5+1 < 8) u
    omega
  have g : (G,6) ∈ pieces (col (board v) (8+j)) := (pieces_iff ((board v).fits _)).mpr (o.link (by omega) m)
  have y : W (G,6) ≤ fee W (col (board v) (8+j)) := Finset.single_le_sum (fun _ _ => Nat.zero_le _) g
  have l : 8+j < len v.val := by rw [← code_n];exact m
  have a := actual_fee (s:=v.val) (by omega) l (List.getElem?_eq_getElem l) w m.le
  change fee W (col (board v) (8+j)) + 1 = _ at a
  omega

theorem Base.exact (o : Base (board v)) : wt 4 (board v) = rho v ∧ R5Global.Layers.Eps.Limit (rho v) := by
  obtain ⟨e,h⟩ := o.words
  obtain ⟨l,s,g,u,_,r⟩ := R5ZChain.RankBridge.closed e h
  have b : R5Global.Atom (R5Z.Roots.raw v) := by
    have q : 1 ∉ v.val.val.drop 8 := fun a => (by decide : ¬4 < 1) (h 1 a)
    unfold R5Z.Roots.raw R5Global.Atom
    rw [e];simp [R5ZChain.RankBridge.head,q];decide
  have m : ∀ z : 4 < len v.val, v.val.val[4] = 2 := by
    intro z;have k : v.val.val[4]? = some 2 := by rw [e];rfl
    rw [List.getElem?_eq_getElem z] at k;exact Option.some.inj k
  obtain ⟨v',k,t,_,z⟩ := R5Z.Roots.excise b (by decide : 0 < 4)
    (by have := o.size;rw [board,code_n] at this;omega) m
  have eq : v' = s := by apply Subtype.ext;rw [k,g,R5Z.Roots.raw];nth_rw 1 [e];rfl
  subst v'
  refine ⟨?_,l⟩
  apply (isNormal_opow one_lt_omega0).strictMono.injective
  change ω ^ wt 4 (code v.val) = ω ^ rho v
  rw [← z,← t.power,← r,l.2.1]
end R5ZChainContinue
