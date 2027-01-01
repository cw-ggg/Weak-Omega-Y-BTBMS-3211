import R5ZLowEndpoint
import R5ZChainCuts
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

open R5WEqualityWindow (atTerm termRank)
open R5TriProbe (R)
open R5Translator (EqualRank)
open OmegaY.PTO (rho)
open R5PointAnchor (child)

namespace Path

theorem exact_term (d : ℕ) : (atTerm d).val.val = R5ZCheck.Chain.ordinary [] (d+1) := by
  change (R5WEqualityWindow.term d).val = _
  rw [R5WEqualityWindow.forest];rfl

theorem raw (d n : ℕ) : (child (atTerm d) n).val.val =
    R5ZCheck.Chain.ordinary (List.replicate n d) d :=
  R5ZCheck.Chain.actual _ [] d n (exact_term d)

theorem previous (d : ℕ) : child (atTerm (d+1)) 0 = atTerm d := by
  apply Subtype.ext;apply Subtype.ext;rw [raw,exact_term];rfl

theorem first : EqualRank [1,2] (child (atTerm 0) 0).val.val := by
  rw [raw]
  let g := R5Global.Layers.ELimit.Global.powers R5Translator.Integration.source
  have h := R5Global.Closure.term g (.up (R5Global.Closure.one g))
  exact R5Translator.unified.sound (R5Global.Layers.ELimit.Global.pair R5Translator.Integration.source h).1

theorem second : EqualRank [1,3,4,2,5,8,10] (child (atTerm 0) 1).val.val := by
  rw [raw];exact R5Z.Base.mark

theorem lower (d n : ℕ) : R (child (atTerm d) (if d = 0 then 1 else 0)) < rho (branch d n) := by
  cases d with
  | zero =>
    obtain ⟨y,b,e,h,q⟩ := second
    have a : b = child (atTerm 0) 1 := Subtype.ext (Subtype.ext h)
    rw [if_pos rfl,← a,← q,compare,e,formula]
    exact List.Lex.cons (List.Lex.cons (List.Lex.rel (show 4 < H 0 by decide)))
  | succ d =>
    rw [if_neg (Nat.succ_ne_zero d),previous,R5TriProbe.at_term]
    apply (anchors d).2.trans
    apply (compare _ _).mpr;rw [formula]
    exact List.Lex.cons (List.Lex.cons List.Lex.nil)
end Path
end
end R5ZChain
