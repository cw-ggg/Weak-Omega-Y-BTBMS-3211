import R5ZChainHZYLeaf

/-! 同一低窗中把两向严格界和等号分别还原为数字比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZChain.HZY
open R5Global.Layers
open R5Series.Figure (raw)
open R5ZChain.RankBridge
open R5TriProbe (R)
open R5WReselectReview (Cut)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
noncomputable section

theorem knownD : Eps.Limit (R D) := by
  apply limit_of_last _ ((positive_limit 0 0).1.trans order.1)
  rw [double_eq,Eps.LastB,R5Global.Level.RawClean]
  simp only [doubleRaw,headD,R4Validity.enc_node,R4Validity.col,R4Validity.cell,
    R4Validity.enc_empty,List.map_cons,List.map_nil];decide +kernel

theorem knownC : Eps.Limit (R C) := by
  apply limit_of_last _ (knownD.1.trans order.2.1)
  rw [cap_eq,Eps.LastB,R5Global.Level.RawClean]
  simp only [capRaw,headD,R4Validity.enc_node,R4Validity.col,R4Validity.cell,
    R4Validity.enc_empty,List.map_cons,List.map_nil];decide +kernel

def Local (x : Cut) (s : GeneratedExpr) := Beyond.Inner 0 (raw s x)

theorem local_exists {x : Cut} (a : R A ≤ R x) (b : R x ≤ R U) : ∃! s, Local x s :=
  window ((zero_lt_one.trans (positive_limit 0 0).1).trans_le a) (b.trans_lt (anchors 0).2)

def digits (s : GeneratedExpr) := 1 :: s.val.val.drop 2

structure Test (v : GeneratedExpr) (x : Cut) (s : GeneratedExpr) (z : List ℕ) : Prop where
  lower : rho v < R x ↔ z < digits s
  same : rho v = R x ↔ z = digits s
  upper : R x < rho v ↔ digits s < z

theorem test {v s : GeneratedExpr} {x : Cut} {w : List ℕ} (l : Local x s) (q : Eps.Limit (R x))
    (e : v.val.val = head 0 ++ w) (b : ∀ i ∈ w, 4 < i) : Test v x s (low 0 ++ w) := by
  obtain ⟨t,g,f,j,k⟩ := (closed e b).2
  obtain ⟨u,a,c,d,r⟩ := inner_suffix l q.2.1
  constructor
  · rw [k,← r,← g,digits,← a];exact R5Z.Letter.rank_iff f.toThin j c.toThin d
  · rw [k,← r,← g,digits,← a]
    exact ⟨fun h => congrArg Subtype.val (R5Z.Letter.unique f.toThin j c.toThin d h),
      fun h => congrArg _ (Subtype.ext h)⟩
  rw [k,← r,← g,digits,← a];exact R5Z.Letter.rank_iff c.toThin d f.toThin j

theorem leaf_test {s : GeneratedExpr} {x : Cut} (l : Local x s) (q : Eps.Limit (R x)) :
    Test (branch 0 0) x s [1,2,5,13,21] ∧ Test (left 0) x s [1,2,5,13,21,23] ∧
    Test (smallNode 0) x s [1,2,5,13,21,23,5,8,10] ∧ Test (right 0) x s [1,2,5,13,21,24] ∧
    Test (native 0) x s [1,2,5,13,21,25] := by
  refine ⟨test l q (w:=[]) zero_words.1 (by simp),test l q (w:=[23]) zero_words.2.1 (by simp),
    test l q (w:=[23,5,8,10]) (by rw [candidate_word,zero_words.2.1];rfl) (by decide),
    test l q (w:=[24]) zero_words.2.2.1 (by simp),test l q (w:=[25]) zero_words.2.2.2 (by simp)⟩

def pen := (between 0 0 22 (by decide) (by decide)).choose

theorem pen_word : pen.val.val = Z ++ [22] := (between 0 0 22 (by decide) (by decide)).choose_spec

theorem pen_order : rho (branch 0 0) < rho pen ∧ rho pen < rho (left 0) := by
  rw [compare,compare,pen_word,zero_words.1,zero_words.2.1];decide

theorem transfer : OmegaY.Normalization.Bridge.ry (OmegaY.Normalization.Bridge.read (left 0).val) ≤ R C ↔
    rho (left 0) ≤ R C := by rw [left,(slice_common 0 0 (by decide)).rank]
end
end R5ZChain.HZY
