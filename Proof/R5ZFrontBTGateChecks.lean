import R5ZStableInflatePure
import R5ZFrontBTGateNative
import R5ZStableBTTest

/-! graded_provisional_cases §1 的 n = 1，j = 0，m = *。 -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
namespace R5ZFrontBTGate
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZRaisedBT R5Z.Cantor
open R5ZZoneBTRun hiding read
open R5ZHeadWF (bFace)
open R5Z.Cantor.Codec (forests)
open R5ZRaisedBT.Test (innerKid double target)
open R5ZRaiseDescBT.Example (lastFix spare)

def trial : Forest := .node [doubleRoot,[(1,.node [bare 2])],bare 2,twice 3,
  [(1,.empty),(1,.empty),(1,.empty)],twice 5,[(6,.node [bare 7])],[(7,.empty),(5,.empty)]]

def inner : Forest := .node [doubleRoot,[(1,.node [bare 2])],pair 2]

def result (j : ℕ) : Forest :=
  .node ([doubleRoot,[(1,.node [bare 2])],bare 2] ++ List.replicate (j+1) (twice 3))

theorem bottom : q 0 double = some none ∧ run 0 0 double = none := by decide +kernel

theorem repeated : read 1 lastFix = some (some innerKid) ∧ q 1 lastFix = some (some spare) := by
  decide +kernel

theorem holes : supportLeaves spare = [forests.tag 1] ∧ width spare = 2 ∧
    projection inner spare = some (some (result 2)) ∧
    projection inner trial (some (result 2)) = some (some (result 3)) := by decide +kernel

theorem gap : q 0 inner = some (some (result 0)) ∧
    projection inner trial = some (some (result 1)) ∧
    result 0 < trial ∧ trial < result 1 ∧ trial < inner := by decide +kernel

theorem trial_safe : R5ZRaiseImageBT.SafeHead trial := by
  refine .keep rfl ?_ ?_ (.gap (p:=2) rfl ⟨1,rfl⟩ (by decide +kernel) ?_)
  · intro e m;obtain rfl := List.mem_singleton.mp m;exact ⟨0,rfl⟩
  · intro e m;obtain rfl := List.mem_singleton.mp m
    exact .gap (p:=2) rfl ⟨1,rfl⟩ (by decide +kernel) (.nil _ _)
  refine .keep rfl ?_ ?_ (.keep rfl ?_ ?_ (.keep rfl ?_ ?_ (.keep rfl ?_ ?_ (.nil _ _))))
  · intro e m;simp at m;subst e;exact ⟨0,rfl⟩
  · intro e m;simp at m;subst e;exact .nil _ _
  · intro e m;simp [twice] at m;subst e;exact ⟨2,rfl⟩
  · intro e m;simp [twice] at m;subst e;exact .nil _ _
  · intro e m;obtain rfl := List.mem_singleton.mp m;exact ⟨3,rfl⟩
  · intro e m;obtain rfl := List.mem_singleton.mp m
    exact .gap (p:=7) rfl ⟨4,rfl⟩ (by decide +kernel) (.nil _ _)
  · intro e m;rcases List.mem_cons.mp m with rfl|m
    · exact ⟨4,rfl⟩
    obtain rfl := List.mem_singleton.mp m;exact ⟨2,rfl⟩
  intro e m;rcases List.mem_cons.mp m with rfl|m
  · exact .nil _ _
  obtain rfl := List.mem_singleton.mp m;exact .nil _ _

theorem local_trial : Shape trial ∧ Queries.Tagged forests (supportLeaves trial) := by
  refine ⟨⟨⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,trial_safe,?_⟩,?_⟩
  · have e : names trial = [rootBT,forests.tag 0,rootBT] := by decide +kernel
    obtain ⟨x,j,_⟩ := R5ZBTAdmit.root_exists
    obtain ⟨z,k,_⟩ := finite_rank 0
    intro y m;rw [e] at m
    simp at m;rcases m with rfl|rfl|rfl
    · exact ⟨_,j.symm⟩
    · exact ⟨_,k⟩
    exact ⟨_,j.symm⟩
  rw [show supportLeaves trial = [forests.tag 0] by decide +kernel]
  exact fun _ m => ⟨0,List.mem_singleton.mp m⟩

open BTBMS.Scan BTBMS.Closure R5Z.Phys R5Z.BT
open R5WReselectReview (Cut)
open R5WEqualityWindow (term earlier)

/-- 原生证书只从已有共尾点沿实际展开读出。 -/
theorem inner_native : Native (.node [[],[(0,.node [bare 1])],R5ZZoneBTRun.pair 1]) := by
  let a : Cut := ⟨term 0,earlier 0⟩
  have start : a.val.val = limitAt 0 := R5WEqualityWindow.forest 0
  have go (x : Cut) (n : ℕ) : (R5PointAnchor.child x n).val.val = (expand x.val.val n).getD Tree.empty := by
    rw [R5PointAnchor.expand];rfl
  refine ⟨[1,1,1,1,1,2,1,1,1].foldl R5PointAnchor.child a,?_⟩
  simp only [List.foldl_cons,List.foldl_nil,go,start]
  let A : Forest := .node [[],[(0,.node [bare 1])],R5ZZoneBTRun.pair 1]
  let a₁ : Forest := .node [[],[(0,.node [R5ZZoneBTRun.pair 1])]]
  let a₂ : Forest := .node [[],[(0,.node [bare 1,bare 2])]]
  let a₃ : Forest := .node [[],[(0,.node [bare 1,bare 1])]]
  let piece (x : ℕ) : ℕ × Forest := (x,.node [bare (x+1)])
  let a₄ : Forest := .node [[],[piece 0,piece 0]]
  let a₅ : Forest := .node [[],[piece 0,(0,.empty)]]
  let a₆ : Forest := .node [[],[piece 0],[piece 1]]
  let a₇ : Forest := .node [[],[piece 0],twice 1]
  let a₈ : Forest := .node [[],[piece 0],[(1,.empty),(0,.node [bare 2])]]
  have e1 : (expand (limitAt 0) 1).getD Tree.empty = a₁ := by
    rw [expand,show tailLayer (limitAt 0) = 1 by rfl']
    have zero : rootAppendingStart [(0, Tree.node [twice 1])] 1 (twice 1) 2 = 0 := by
      change scanCount [_] [_] = 0
      rw [scanCount.eq_3]
      exact scanCount.eq_2 _ _
    unfold twice at zero
    simp [zero,a₁,R5ZZoneBTRun.pair,lowRoot,bare,limitAt,Tree.cols,iterDown,replaceAt,mapLast,
      skipLayers,nextLayer,lastEntry?,List.getLast?,rootAt,tailNum,leftCount,ascendReplace,
      isSpecial,rootLayer,rootLayerAux]
    repeat' first | refine And.intro ?_ ?_ | rfl
  have e2 : (expand (a₁) 1).getD Tree.empty = a₂ := by
    rw [expand,show tailLayer (a₁) = 1 by rfl']
    simp [a₁,a₂,R5ZZoneBTRun.pair,lowRoot,bare,Tree.cols,iterDown,replaceAt,mapLast,
      skipLayers,nextLayer,lastEntry?,List.getLast?,rootAt,tailNum,leftCount,ascendReplace,
      isSpecial,rootLayer,rootLayerAux]
    repeat' first | refine And.intro ?_ ?_ | rfl
  have e3 : (expand (a₂) 1).getD Tree.empty = a₃ := by
    rw [expand,show tailLayer (a₂) = 1 by rfl']
    simp [Tree.empty,a₂,bare,Tree.cols,iterDown,replaceAt,mapLast,
      skipLayers,nextLayer,lastEntry?,List.getLast?,rootAt,tailNum,leftCount,ascendReplace,
      isSpecial,rootLayer,rootLayerAux]
    rw [show rootAppendingStart [(1, Tree.node [])] 2 [(2, Tree.node [])] 3 = 0 by exact scanCount.eq_2 _ _]
    rfl
  have e4 : (expand (a₃) 1).getD Tree.empty = a₄ := by rfl'
  have e5 : (expand (a₄) 1).getD Tree.empty = a₅ := by rfl'
  have e6 : (expand (a₅) 2).getD Tree.empty = a₆ := by rfl'
  have e7 : (expand (a₆) 1).getD Tree.empty = a₇ := by rfl'
  have e8 : (expand (a₇) 1).getD Tree.empty = a₈ := by rfl'
  have e9 : (expand (a₈) 1).getD Tree.empty = A := by rfl'
  rw [e1,e2,e3,e4,e5,e6,e7,e8,e9]

theorem inner_valid : bFace.Fin inner := by
  obtain ⟨x,e⟩ := inner_native
  have s : Strong x.val.val := by rw [←e];exact R5ZPaste.plain_iff.mp (by decide +kernel)
  have l : inner = lift x.val.val := by rw [←e];decide +kernel
  have n : doubleRoot ∉ x.val.val.cols := by rw [←e];decide +kernel
  apply fin (n:=0) ⟨⟨by decide +kernel,.inr ⟨x,s,n,l⟩⟩,by decide +kernel⟩
  rw [show supportLeaves inner = [] by decide +kernel];simp

theorem gap_test : Stable (result 1) ∧ ((result 1 < trial) → inner < trial) := by
  obtain ⟨w,e,r,j,_⟩ := projected (v:=none) inner_valid local_trial.1 local_trial.2 (by simp)
  obtain rfl := Option.some.inj (gap.2.1.symm.trans e)
  exact ⟨r _ rfl,by simpa using j⟩

/-- p+1 处的两裸付款经 p 指到外根，实际后缀严格越界。 -/
theorem failed_return : ¬ Deferred trial := by
  let E := R5ZStableBT.decodeHead trial
  have up : IsUpward E (outer 5) 2 0 := by rfl'
  have lv : InLevel (outer 5) 2 0 := fun e => (by contradiction)
  have q : query E (outer 5) 2 = two := by decide +kernel
  have a : Along E (outer 5) 2 0 := by
    apply Relation.ReflTransGen.single
    refine ⟨outer 4,rfl,?_⟩
    rw [query_eq,q,resp,scan_eq]
    decide +kernel
  have g : (outer 5).resolve 0 0 = some (outer 0) := rfl
  intro fail
  have l := fail up lv a g ⟨rfl,.inr q⟩
  exact (show shift 0 ((outer 5).num 0-0) (suffix E (outer 0)
    (pos (R5Z.Phys.row E (outer 0)) (query E (outer 5) 2))) < suffix E (outer 5) 2 by decide +kernel).not_ge l

theorem rejected : ¬ RealHead trial := by
  intro a
  obtain ⟨x,e⟩ := (real_iff local_trial.1 local_trial.2).mp a
  apply failed_return
  rw [Deferred,e]
  intro _ _ _ _ i l b r _
  exact (native_cut x.val.property i l b r).le

theorem trial_window : Window trial := by
  unfold Window
  decide +kernel

/-- 此例还通过共尾截界，但单独压名会误判候选比较。 -/
theorem collision : bFace.Fin inner ∧ Shape trial ∧ Queries.Tagged Codec.forests (supportLeaves trial) ∧
    Window trial ∧ ¬RealHead trial ∧ q 0 inner = some (some (result 0)) ∧ result 0 < trial ∧
    projection inner trial = some (some (result 1)) ∧ trial < result 1 ∧ trial < inner :=
  ⟨inner_valid,local_trial.1,local_trial.2,trial_window,rejected,gap.1,gap.2.2.1,gap.2.1,gap.2.2.2⟩
end R5ZFrontBTGate
