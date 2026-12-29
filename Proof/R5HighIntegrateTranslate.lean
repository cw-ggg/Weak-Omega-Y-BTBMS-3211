import R5HighIntegrate

/-! 高位种子的闭式互译和它在两原序中的精确位置。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
namespace R5HighIntegrate
open OmegaY.PTO R5WEqualityWindow R5WReselectReview Ordinal
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5TriProbe (L R node)

/-- 原弱词直接生成普通森林，定义域恰为下标至少二的种子。 -/
def toOrdinary : List ℕ → Option BTBMS.Forest
  | [1,K+4] => some (L (K+1))
  | _ => none

/-- 由内层列数计算候选下标。两列分别对应末列单裸和至少一列双裸。 -/
def index : BTBMS.Forest → ℕ
  | .node [[],[(0,h)]] => h.cols.length - 2
  | _ => 0

/-- 只有完全符合种子形状才输出。 -/
def toWeak (x : BTBMS.Forest) : Option (List ℕ) :=
  if x = L (index x + 1) then some [1,index x + 4] else none

theorem toOrdinary_root (K : ℕ) :
    toOrdinary (root (K+2)).val.val = some (L (K+1)) := rfl

theorem index_L (K : ℕ) : index (L (K+1)) = K := by
  simp [index,L,BTBMS.Tree.cols,R5TriProbe.pairs]

theorem toWeak_L (K : ℕ) : toWeak (L (K+1)) = some (root (K+2)).val.val := by
  simp [toWeak,index_L]

/-- 在原始词与森林的全部输入上给出成功条件。 -/
theorem ordinary_iff (s : List ℕ) (y : BTBMS.Forest) : toOrdinary s = some y ↔
    ∃ K, s = (root (K+2)).val.val ∧ y = L (K+1) := by
  constructor
  · unfold toOrdinary
    split
    · next K => exact fun h => ⟨K,rfl,(Option.some.inj h).symm⟩
    simp
  rintro ⟨K,rfl,rfl⟩
  exact toOrdinary_root K

theorem inverse (s : List ℕ) (y : BTBMS.Forest) : toOrdinary s = some y ↔ toWeak y = some s := by
  rw [ordinary_iff]
  constructor
  · rintro ⟨K,rfl,rfl⟩
    exact toWeak_L K
  unfold toWeak
  split
  · next h => exact fun e => ⟨index y,(Option.some.inj e).symm,h⟩
  simp

/-- 直接由高位夹界与两个共尾性结论重取整体等式。 -/
theorem equality : omegaType = limitRank := by
  apply le_antisymm
  · apply (seeds_cofinal 2).2
    rintro _ ⟨K,rfl⟩
    exact ((seed K).2.2.2.1.trans (bounded (K+1))).le
  rw [← exhaustion]
  exact Ordinal.iSup_le fun K => ((seed K).2.2.1.trans (rho_lt _)).le

variable (f : Before ≃r R5WReselectReview.below)

theorem rank (x : GeneratedExpr) : R (f x) = rho x := by
  letI := orderF
  exact (R5TriProbe.position _).trans (typein_apply f.toInitialSeg x)

/-- 任意整个原序的同构都逐点实现这对互译公式。 -/
theorem forward (K : ℕ) : f (root (K+2)) = node (K+1) := by
  letI := orderF
  apply typein_injective R5WReselectReview.below
  rw [← R5TriProbe.position,← R5TriProbe.position,rank]
  exact (seed K).2.1.symm

theorem backward (K : ℕ) : f.symm (node (K+1)) = root (K+2) := by
  rw [← forward f,RelIso.symm_apply_apply]

/-- 普通首代的逆像位于两条可指定下标的弱首代之间。 -/
theorem between (K n : ℕ) :
    Before (child (root (K+2)) n) (f.symm (R5TriProbe.child (K+1) n)) ∧
    Before (f.symm (R5TriProbe.child (K+1) n)) (child (root (K+2)) (2*n+60)) := by
  have h (y : Cut) : rho (f.symm y) = R y := by
    rw [← rank f,RelIso.apply_symm_apply]
  rw [← typein_lt_typein Before,← typein_lt_typein Before]
  change rho _ < rho _ ∧ rho _ < rho _
  rw [h]
  exact ⟨R5HighLow.lower K n,upper K n⟩

/-- 两个计算式成功时恰好读出同一同构的值，且给出从普通三号种子的路径。 -/
theorem translated (x : GeneratedExpr) (y : Cut)
    (ok : toOrdinary x.val.val = some y.val.val) :
    f x = y ∧ toWeak y.val.val = some x.val.val ∧ rho x = R y ∧
    ∃ K, R5TriProbe.follow (BTBMS.seed 3) (R5TriProbe.address (K+1)) = some y.val.val := by
  obtain ⟨K,a,b⟩ := (ordinary_iff _ _).mp ok
  obtain rfl : x = root (K+2) := Subtype.ext (Subtype.ext a)
  obtain rfl : y = node (K+1) := Subtype.ext (Subtype.ext b)
  exact ⟨forward f K,toWeak_L K,(seed K).2.1.symm,K,(seed K).1⟩

/-- 兼容整个高位种子族与两侧首代比较的同一个原序同构。 -/
theorem endpoint : ∃ g : Before ≃r R5WReselectReview.below,
    (∀ K, g (root (K+2)) = node (K+1)) ∧ (∀ K, g.symm (node (K+1)) = root (K+2)) ∧
    ∀ K n, Before (child (root (K+2)) n) (g.symm (R5TriProbe.child (K+1) n)) ∧
      Before (g.symm (R5TriProbe.child (K+1) n)) (child (root (K+2)) (2*n+60)) := by
  letI := orderF
  obtain ⟨g⟩ : Nonempty (Before ≃r R5WReselectReview.below) := type_eq.mp equality
  exact ⟨g,forward g,backward g,between g⟩

end R5HighIntegrate
