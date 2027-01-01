import R5ZFullPairRankBranch
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5ZFullPairRank
open R5TriProbe (R)
open R5PointAnchor (child Live code)
open R5WReselectReview (Cut)
open OmegaY.PTO (rho)
open R5ZYLiftPosition (point point_word sourceAt)
open R5Translator (EqualRank)
open Ordinal
noncomputable section

theorem slot_live (k n : ℕ) : Live (code (child (dst k true) (n+1))) := by
  rw [code,special,slots,R4Validity.enc_node,List.map_cons,List.map_cons,List.map_nil,
    List.replicate_succ' (n:=n),←List.append_assoc,R4Validity.col_snoc]
  exact ⟨_,_,_,_,rfl⟩

theorem previous (k n : ℕ) : child (child (dst k true) (n+1)) 1 = child (dst k true) n := by
  apply Subtype.ext;apply Subtype.ext;rw [rows,special];rfl

/-- 第二支号任意为正时，每个选点都在相邻两个特殊步之间。 -/
theorem strip (k n m : ℕ) : R (child (dst k true) n) ≤ R (child (child (dst k true) (n+1)) (m+1)) ∧
    R (child (child (dst k true) (n+1)) (m+1)) < R (child (dst k true) (n+1)) := by
  refine ⟨?_,R5PointAnchor.smaller (slot_live k n).ne _⟩
  rw [← previous k n]
  exact (R5PointAnchor.increasing (slot_live k n)).monotone (by omega : 1 ≤ m+1)

def sample (k : ℕ) (p : Bool) (f : ℕ → ℕ) (n : ℕ) : Cut :=
  if p then child (child (dst k true) (n+1)) (f n+1) else child (dst k false) (n+1)

theorem sample_word (k : ℕ) (p : Bool) (f : ℕ → ℕ) (n : ℕ) :
    (sample k p f n).val.val = array k (if p then n else 0) (if p then f n+1 else n+1) := by
  cases p
  · exact bare_rows _ _
  exact rows _ _ _

theorem sample_limit (k : ℕ) (p : Bool) (f : ℕ → ℕ) :
    (⨆ n, R (sample k p f n)) = R (dst k p) := by
  apply le_antisymm
  · apply Ordinal.iSup_le;intro n
    cases p
    · exact (R5PointAnchor.smaller (live k false).ne _).le
    exact ((strip k n (f n)).2.trans (R5PointAnchor.smaller (live k true).ne _)).le
  rw [R5PointAnchor.rank_limit (live k p)]
  apply Ordinal.iSup_le;intro n
  apply le_trans _ (Ordinal.le_iSup (fun i => R (sample k p f i)) n)
  cases p
  · exact (R5PointAnchor.increasing (live k false)).monotone (Nat.le_succ n)
  exact (strip k n (f n)).1

theorem sample_inc (k : ℕ) (p : Bool) (f : ℕ → ℕ) : StrictMono (fun n => R (sample k p f n)) := by
  apply strictMono_nat_of_lt_succ;intro n
  cases p
  · exact R5PointAnchor.increasing (live k false) (Nat.lt_succ_self (n+1))
  exact (strip k n (f n)).2.trans_le (strip k (n+1) (f (n+1))).1

theorem test {a b : ℕ → Ordinal.{0}} (m : StrictMono a) (n : StrictMono b) :
    (⨆ i, a i) = (⨆ i, b i) ↔ (∀ i, ∃ j, a i < b j) ∧ (∀ i, ∃ j, b i < a j) := by
  constructor
  · intro e;constructor
    · intro i;apply Ordinal.lt_iSup_iff.mp;rw [←e]
      exact (m (Nat.lt_succ_self i)).trans_le (Ordinal.le_iSup _ _)
    intro i;apply Ordinal.lt_iSup_iff.mp;rw [e]
    exact (n (Nat.lt_succ_self i)).trans_le (Ordinal.le_iSup _ _)
  rintro ⟨h,g⟩
  exact le_antisymm (Ordinal.iSup_le fun i => (Ordinal.lt_iSup_iff.mpr (h i)).le)
    (Ordinal.iSup_le fun i => (Ordinal.lt_iSup_iff.mpr (g i)).le)

open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5Z.Cantor (B Y b_score y_score)

theorem eq_iff {s : GeneratedExpr} {t : Cut} {w : List ℕ} {b : BTBMS.Forest}
    (a : s.val.val = w) (d : t.val.val = b) : EqualRank w b ↔ rho s = R t := by
  constructor
  · rintro ⟨s',t',e,u,h⟩
    have q : s' = s := Subtype.ext (Subtype.ext (e.trans a.symm))
    have g : t' = t := Subtype.ext (Subtype.ext (u.trans d.symm))
    rwa [q,g] at h
  exact fun h => ⟨s,t,a,d,h⟩

theorem criterion (p : Bool) (f : ℕ → ℕ) :
    EqualRank (sourceAt p.toNat) (target 0 p) ↔
    (∀ i, ∃ j, rho (y p i) < R (sample 0 p f j)) ∧
    (∀ i, ∃ j, R (sample 0 p f i) < rho (y p j)) := by
  rw [eq_iff (point_word p) (raw 0 p),←(steps p).2,←sample_limit 0 p f]
  exact test (steps p).1 (sample_inc _ _ _)

theorem hzy_test (p : Bool) : EqualRank (sourceAt p.toNat) (target 0 p) ↔
    Ordinal.typein OmegaY.Normalization.Bridge.ltY (sourceOne p) = R (dst 0 p) := by
  rw [index,eq_iff (point_word p) (raw 0 p)]

theorem upper_iff (p : Bool) (f : ℕ → ℕ) :
    Ordinal.typein OmegaY.Normalization.Bridge.ltY (sourceOne p) ≤ R (dst 0 p) ↔
    ∀ i, ∃ j, rho (y p i) < R (sample 0 p f j) := by
  rw [index,←(steps p).2,←sample_limit 0 p f]
  constructor
  · intro h i
    exact Ordinal.lt_iSup_iff.mp (((steps p).1 (Nat.lt_succ_self i)).trans_le
      ((Ordinal.le_iSup (fun i => rho (y p i)) _).trans h))
  exact fun h => Ordinal.iSup_le fun i => (Ordinal.lt_iSup_iff.mpr (h i)).le

theorem zero_gap (p : Bool) : R (child (dst 0 p) 0) ≠ rho (y p 0) := by
  have e : y p 0 = OmegaY.PTO.root 1 := by
    apply Subtype.ext;apply Subtype.ext;rw [y,Copy.weak];cases p <;> rfl
  rw [e]
  change _ ≠ OmegaY.PTO.b (0+1)
  rw [R5ZStableSeeds.rank]
  cases p
  · apply ne_of_lt
    rw [R5TriProbe.compare,bare_rows]
    change BTBMS.Tree.node [[]] < R5TriProbe.L 0
    decide +kernel
  rw [zero,R5TriProbe.zero_rank]
  exact (R5TriProbe.upper_rank 0).ne'

theorem return_one : EqualRank (y true 1).val.val (child (dst 0 true) 1).val.val ↔
    EqualRank [1,3,9] (target 0 false) := by rw [one_step,point_word,first,raw];rfl

theorem unbounded (p : Bool) (f : ℕ → ℕ)
    (h : ∀ i, ∃ n, i ≤ n ∧ EqualRank (Copy.series p n)
      (array 0 (if p then n else 0) (if p then f n+1 else n+1))) :
    EqualRank (sourceAt p.toNat) (target 0 p) := by
  have z (i : ℕ) : ∃ n, i < n ∧ rho (y p n) = R (sample 0 p f n) := by
    obtain ⟨n,l,e⟩ := h (i+1)
    exact ⟨n,l,(eq_iff (Copy.weak p n) (sample_word 0 p f n)).mp e⟩
  apply (criterion p f).mpr
  constructor
  · intro i;obtain ⟨n,l,e⟩ := z i;exact ⟨n,((steps p).1 l).trans_eq e⟩
  intro i;obtain ⟨n,l,e⟩ := z i;exact ⟨n,(sample_inc 0 p f l).trans_eq e.symm⟩
end
end R5ZFullPairRank
