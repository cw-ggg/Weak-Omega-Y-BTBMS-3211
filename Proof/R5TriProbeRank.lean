import R5TriProbePath
import R5WEqualityWindowRank

/-! 在全标准域中取严格初段序型。只使用 3211 以下的良序。 -/
set_option autoImplicit false
namespace R5TriProbe
open R5WReselectReview R5WEqualityWindow Ordinal
noncomputable section
attribute [local instance] orderF

/-- 第零子项正好回到前一个 F 项。 -/
theorem at_zero (k : ℕ) : A (k+1) 1 = (term k).val := by
  rw [forest]; rfl

theorem from_term (k : ℕ) : follow (term k).val (suffix k) = some (L k) := by
  apply (decode (term k).property _).1
  rw [term,R4Validity.read_eq,code_L]
  exact raw_suffix k

theorem return_step (k : ℕ) : BTBMS.expand (L (k+1)) 0 = some (term k).val := by
  rw [first,at_zero]

theorem upper (k : ℕ) : L k < (term k).val := (lt_next k).trans_eq (at_zero k)

theorem lower (k : ℕ) : (term k).val < L (k+1) := by
  rw [← at_zero]
  exact (children (k+1) 0).2

def node (k : ℕ) : Cut := ⟨⟨L k,(generated k).2⟩,lt_trans (upper k) (earlier k)⟩

def child (k n : ℕ) : Cut :=
  ⟨⟨A k (n+1),(children k n).1⟩,lt_trans (children k n).2 (node k).property⟩

theorem order (x : Cut) : IsWellOrder _ (pred x.val) :=
  (segment x.property).toRelEmbedding.isWellOrder

def R (x : Cut) := @type _ (pred x.val) (order x)

theorem position (x : Cut) : R x = typein below x := by
  letI := order x
  exact (typein_top (segment x.property)).symm

theorem compare (x y : Cut) : R x < R y ↔ x.val.val < y.val.val := by
  rw [position,position]
  exact typein_lt_typein below

theorem at_term (k : ℕ) : R (atTerm k) = termRank k := rfl

theorem upper_rank (k : ℕ) : R (node k) < termRank k :=
  (compare (node k) (atTerm k)).mpr (upper k)

theorem bounds {k : ℕ} (hk : 1 ≤ k) :
    termRank (k-1) < R (node k) ∧ R (node k) < termRank k := by
  refine ⟨?_,upper_rank k⟩
  apply (compare (atTerm (k-1)) (node k)).mpr
  have h := lower (k-1)
  rw [Nat.sub_add_cancel hk] at h
  exact h

theorem increasing_L : StrictMono (fun k => R (node k)) := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact (upper_rank k).trans ((compare (atTerm k) (node (k+1))).mpr (lower k))

/-- 每个严格前驱都有一个可由其语法大小控制的、更大的 L 项。 -/
theorem cofinal_L (x : Cut) : ∃ k, 1 ≤ k ∧ k ≤ BTBMS.Scan.mu x.val.val + 2 ∧ x.val.val < L k := by
  obtain ⟨n,_,h,l⟩ := cofinal x
  exact ⟨n+1,by omega,by omega,lt_trans l (lower n)⟩

theorem limit_L : (⨆ k, R (node k)) = limitRank := by
  refine le_antisymm (Ordinal.iSup_le fun k => ((upper_rank k).trans (bounded k)).le) ?_
  rw [← exhaustion]
  apply Ordinal.iSup_le
  intro k
  exact ((compare (atTerm k) (node (k+1))).mpr (lower k)).le.trans
    (Ordinal.le_iSup (fun j => R (node j)) (k+1))

theorem increasing_A (k : ℕ) : StrictMono (fun n => R (child k n)) := by
  intro n m h
  apply (compare _ _).mpr
  exact BTBMS.Closure.expand_strictMono (BTBMS.Closure.std_inL (generated k).2)
    (by simp [L,BTBMS.Tree.cols]) (by simp [L,BTBMS.Tree.empty]) h (first k n) (first k m)

theorem zero_rank (k : ℕ) : R (child (k+1) 0) = termRank k := by
  have h : child (k+1) 0 = atTerm k := Subtype.ext (Subtype.ext (at_zero k))
  rw [h,at_term]

theorem intermediate (k n : ℕ) :
    termRank k < R (child (k+1) (n+1)) ∧ R (child (k+1) (n+1)) < R (node (k+1)) := by
  rw [← zero_rank]
  exact ⟨increasing_A _ (Nat.succ_pos _),(compare _ _).mpr (children _ _).2⟩

theorem cofinal_A (k : ℕ) (x : BTBMS.Std) (l : x.val < L k) :
    ∃ n, 1 ≤ n ∧ n ≤ BTBMS.Scan.mu x.val + 1 ∧ x.val < A k (n+1) := by
  obtain ⟨n,y,a,b,h,t⟩ := BTBMS.Closure.cofinal_bound x.property
    (BTBMS.Closure.std_inL (generated k).2) l (by simp [L,BTBMS.Tree.cols])
  rw [first] at h
  cases Option.some.inj h
  exact ⟨n,a,b,t⟩

theorem limit_A (k : ℕ) : (⨆ n, R (child k n)) = R (node k) := by
  refine le_antisymm (Ordinal.iSup_le fun n => ((compare _ _).mpr (children k n).2).le) ?_
  apply le_of_forall_lt
  intro a ha
  have h : a < limitRank := (ha.trans (upper_rank k)).trans (bounded k)
  obtain ⟨x,rfl⟩ := typein_surj below h
  rw [← position] at ha ⊢
  obtain ⟨n,_,_,l⟩ := cofinal_A k x.val ((compare _ _).mp ha)
  exact ((compare x (child k n)).mpr l).trans_le (Ordinal.le_iSup _ n)

end
end R5TriProbe
