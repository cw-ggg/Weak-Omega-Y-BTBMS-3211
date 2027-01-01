import R5ZSelfWindowRun
/-! 等秩等价于每个真实标尺前缀都由某条普通真支命中。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5ZSelfWindow
open R5ZSelfRank (dst src marker Local array)
open R5ZSelfReadY (original)
open R5ZSelfPassBT (B₀)
open R5TriProbe (R)
open R5Translator (EqualRank)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Series.Figure.Gate (root_positive)
open Ordinal
open scoped Ordinal
noncomputable section

theorem readValue (n : ℕ) : rho (read n) = OmegaY.PTO.b 2 * R (line n) := by
  rw [(localRead n).1.1.info.2,(doubleLine n).1.2.1]

theorem readInc : StrictMono (fun n => rho (read n)) := by
  intro i j h
  change rho (read i) < rho (read j)
  rw [readValue,readValue]
  exact (isNormal_mul_right (root_positive 0)).strictMono (increasing h)

theorem readSup : (⨆ n, rho (read n)) = OmegaY.PTO.b 2 * R dst := by
  simp_rw [readValue]
  rw [←cofinal,(isNormal_mul_right (root_positive 0)).map_iSup bddAbove_of_small]

theorem aboveIff : rho src < R dst ↔ ∃ n, marker < (read n).val.val := by
  rw [←(isNormal_mul_right (root_positive 0)).strictMono.lt_iff_lt,←readSup,←value,
    Ordinal.lt_iSup_iff]
  simp_rw [R5Global.less,word]

theorem belowIff : R dst < rho src ↔ ∃ k, ∀ n, (read n).val.val < (part k).val.val := by
  rw [←(isNormal_mul_right (root_positive 0)).strictMono.lt_iff_lt,←readSup,←value,←supParts]
  simp_rw [←R5Global.less]
  constructor
  · intro e
    obtain ⟨k,h⟩ := Ordinal.lt_iSup_iff.mp e
    exact ⟨k,fun n => (Ordinal.le_iSup _ n).trans_lt h⟩
  rintro ⟨k,h⟩
  exact (Ordinal.iSup_le (fun n => (h n).le)).trans_lt ((small k).trans_eq supParts.symm)

theorem hit {k n : ℕ} : (part k).val.val <+: (read n).val.val ↔
    rho (part k) ≤ rho (read n) ∧ rho (read n) < rho ruler := partCut k _

theorem eventual (e : EqualRank original B₀) (k : ℕ) :
    ∃ N, ∀ n ≥ N, (part k).val.val <+: (read n).val.val := by
  have q : rho ruler = ⨆ n, rho (read n) := by rw [value,readSup,R5ZSelfRank.equal.mp e]
  obtain ⟨i,h⟩ := Ordinal.lt_iSup_iff.mp ((small k).trans_eq q)
  refine ⟨i,fun n l => hit.mpr ⟨h.le.trans (readInc.monotone l),?_⟩⟩
  rw [q]
  exact (readInc (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup _ (n+1))

theorem exact : EqualRank original B₀ ↔ ∀ k, ∃ n, (part k).val.val <+: (read n).val.val := by
  constructor
  · intro e k
    obtain ⟨N,h⟩ := eventual e k
    exact ⟨N,h N le_rfl⟩
  intro witnesses
  have b (n : ℕ) : rho (read n) < rho ruler := by
    induction n with
    | zero =>
      obtain ⟨j,h⟩ := witnesses 0
      exact (readInc.monotone (Nat.zero_le j)).trans_lt (hit.mp h).2
    | succ n ih =>
      obtain ⟨k,u⟩ := Ordinal.lt_iSup_iff.mp (ih.trans_eq supParts.symm)
      obtain ⟨j,h⟩ := witnesses k
      have l : n < j := readInc.lt_iff_lt.mp (u.trans_le (hit.mp h).1)
      exact (readInc.monotone l).trans_lt (hit.mp h).2
  rw [R5ZSelfRank.equal,←(isNormal_mul_right (root_positive 0)).strictMono.injective.eq_iff,
    ←value,←readSup]
  refine le_antisymm ?_ (Ordinal.iSup_le fun n => (b n).le)
  rw [←supParts]
  apply Ordinal.iSup_le
  intro k
  obtain ⟨n,h⟩ := witnesses k
  exact (hit.mp h).1.trans (Ordinal.le_iSup _ n)

theorem firstTest (e : EqualRank original B₀) :
    ∃ N, ∀ n ≥ N, [1,4,2,5,15,24,50] <+: (read n).val.val := by
  have u := eventual e 0
  rw [partZero] at u;exact u

theorem runTest : EqualRank original B₀ ↔ ∀ k, ∃ n, Run (read n) k := by
  simp_rw [exact,runIff]

theorem diagonal : EqualRank original B₀ ↔ ∀ k, ∃ x s, Local x s ∧
    (array (k+1)).cols <+: x.val.val.cols ∧ Run s k := by
  constructor
  · intro e k
    obtain ⟨i,h⟩ := eventual e k
    refine ⟨_,_,localRead (max i k),?_,(runIff _ _).mp (h _ (le_max_left _ _))⟩
    rw [written];exact rowNested (le_max_right _ _)
  intro p
  have t (k : ℕ) : ∃ s, rho (read k) ≤ rho s ∧ rho s < ⨆ n, rho (read n) ∧
      rho (part k) ≤ rho s ∧ rho s < rho ruler := by
    obtain ⟨x,s,h,v,g⟩ := p k
    obtain ⟨l,u⟩ := (rowCut k x).mp v
    obtain ⟨j,q⟩ := Ordinal.lt_iSup_iff.mp (u.trans_eq cofinal.symm)
    refine ⟨s,?_,?_,(partCut _ _).mp ((runIff _ _).mpr g)⟩
    · rw [←not_lt,R5Global.less]
      exact fun a => l.not_gt ((R5TriProbe.compare _ _).mpr ((h.1.1.lt (localRead k).1.1).mp a))
    apply lt_of_lt_of_le _ (Ordinal.le_iSup (fun n => rho (read n)) j)
    exact (R5Global.less _ _).mpr ((h.1.1.lt (localRead j).1.1).mpr ((R5TriProbe.compare _ _).mp q))
  rw [R5ZSelfRank.equal,←(isNormal_mul_right (root_positive 0)).strictMono.injective.eq_iff,
    ←value,←readSup]
  refine le_antisymm ?_ (Ordinal.iSup_le fun k => ?_)
  · rw [←supParts];apply Ordinal.iSup_le;intro k
    obtain ⟨s,_,h,l,_⟩ := t k;exact l.trans h.le
  obtain ⟨s,l,_,_,h⟩ := t k;exact l.trans h.le

/-- 可预先任取各行保留的裸槽数，甚至全部取零。 -/
theorem stripTest (f : ℕ → ℕ) : EqualRank original B₀ ↔
    ∀ k, ∃ n ≥ k, ∃ s, Local (R5PointAnchor.child (line (n+1)) (f n)) s ∧ Run s k := by
  constructor
  · intro e k
    obtain ⟨i,h⟩ := eventual e k
    let n := max i k
    obtain ⟨l,r⟩ := sandwich n (f n)
    obtain ⟨s,a,_⟩ := R5ZChain.RankBridge.window ((zero_lt_one.trans (one n)).trans l)
      (r.trans ((below _).trans R5ZSelfRank.shortBound))
    refine ⟨n,le_max_right _ _,s,a,(runIff _ _).mp ((partCut _ _).mpr ⟨?_,?_⟩)⟩
    · have u := (hit.mp (h n (le_max_left _ _))).1
      exact u.trans ((R5Global.less _ _).mpr (((localRead n).1.1.lt a.1.1).mpr
        ((R5TriProbe.compare _ _).mp l))).le
    have v := (hit.mp (h (n+1) (Nat.le_succ_of_le (le_max_left _ _)))).2
    exact lt_trans ((R5Global.less _ _).mpr ((a.1.1.lt (localRead (n+1)).1.1).mpr
      ((R5TriProbe.compare _ _).mp r))) v
  intro p
  apply diagonal.mpr;intro k
  obtain ⟨n,b,s,a,g⟩ := p k
  obtain ⟨l,r⟩ := sandwich n (f n)
  exact ⟨_,_,a,(rowCut _ _).mpr ⟨(increasing.monotone b).trans l.le,r.trans (below _)⟩,g⟩
end
end R5ZSelfWindow
