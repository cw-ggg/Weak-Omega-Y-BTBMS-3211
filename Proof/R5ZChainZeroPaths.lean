import R5ZChainZeroFamily

/-! 任意给定的有限同步深度，以及旧族的共同上确界。 -/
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

open R5PointAnchor (duo)
local notation "bar" => R5PointAnchor.bare

theorem children (p : Pair v x) (q : Block v x t y (h+1+1)) (n : ℕ) :
    ∃ w z, Pair w z ∧ Block w z (ch t n) (child y n) (h+1) := by
  induction n with
  | zero => exact ⟨_,_,p,q.first p⟩
  | succ n ih =>
    obtain ⟨w,z,b,r⟩ := ih
    exact ⟨_,_,block b r,q.next p n⟩

def walkY (v : GeneratedExpr) (s : List ℕ) := s.foldl ch v
def walkB (x : Cut) (s : List ℕ) := s.foldl child x

theorem follow (s : List ℕ) (p : Pair v x) (q : Block v x t y (h+1)) (e : s.length ≤ h) :
    Pair (walkY t s) (walkB y s) := by
  induction s generalizing v x t y h with
  | nil => exact block p q
  | cons i s ih =>
    rw [List.length_cons] at e
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    obtain ⟨_,_,b,r⟩ := children p q i
    exact ih b r (by omega)

theorem paths (n : ℕ) (s : List ℕ) (e : s.length ≤ n) :
    R5Translator.EqualRank (walkY (ch Y n) s).val.val (walkB (child X n) s).val.val := by
  obtain ⟨_,p,q⟩ := first n
  exact ⟨_,_,rfl,rfl,(follow s p q e).equal⟩

theorem digits (n : ℕ) : (ch Y n).val.val = Roof.base ++ 4 :: List.replicate (n+1) 5 := by
  have f : (ch Y n).val.val.take 7 = Roof.base := by
    rw [← show min 7 8 = 7 from rfl,← List.take_take,front];rfl
  conv => lhs;rw [(shape n).word,f]

def crest := ch (ch Y 2) 1
def cap := child (child X 2) 1

theorem upper : Pair crest cap := by
  obtain ⟨_,p,r⟩ := first 2
  exact follow [1] p r (by decide)

theorem old (n : ℕ) : (ch crest n).val.val = (Roof.step (n+1)).1 := by
  have h := (shape 2).copy 1
  change Flat crest 10 2 at h
  have u : crest.val.val.take 10 = Roof.crest := by
    rw [crest,show 10 = 7+(0+1)*(2+1) by decide,(shape 2).next 0,(shape 2).series 0,← show min 7 8 = 7 from rfl,← List.take_take,front];rfl
  rw [h.series n,u,Roof.words];rfl

theorem previous_sup : R cap = ELimit.roof (R Roof.X) := by
  have h := (shape 2).copy 1
  change Flat crest 10 2 at h
  rw [← upper.equal,← core,wt_limit h.peak h.size (Nat.zero_le _)]
  have c (n : ℕ) : wt 0 (term h.peak n) = ELimit.level (R Roof.X) (n+1) := by
    obtain ⟨w,z,e,q,_,k⟩ := Roof.members (n+1)
    obtain rfl : w = ch crest n := Subtype.ext (Subtype.ext ((congrArg Prod.fst e).symm.trans (old n).symm))
    rw [← R5Series.native _ h.size,core,q,k]
  apply le_antisymm (Ordinal.iSup_le fun n => ((c n).trans_lt (ELimit.lower _ _)).le)
  apply Ordinal.iSup_le;intro n;apply le_trans _ (Ordinal.le_iSup _ n)
  rw [c];exact (Eps.gt _).le

theorem chain : ELimit.roof (R Roof.X) < R (child X 2) ∧ R (child X 2) < R X ∧ R X < R D ∧
    R X < rho Roof.upper ∧ R X < rho (branch 0 0) := by
  rw [← previous_sup]
  refine ⟨R5PointAnchor.smaller (active (colX 2)).ne _,R5PointAnchor.smaller (by simp [rawX]) _,
    Roof.earlier ?_,?_,?_⟩
  · rw [seed,Roof.rootCols,List.append_assoc];exact List.prefix_append _ _
  · rw [← equal.equal,R5ZChain.compare,word,Roof.upper_word];decide
  rw [← equal.equal,R5ZChain.compare,word,zero_words.1];decide
end
end R5ZChain.HZY.Zero
