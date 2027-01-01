import R5ZStableSeedsY
import R5ZStableSeedsBT

/-! 从两条实头等式到两向查询程序。 -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace R5ZStableSeeds
open R5Z.Cantor R5Z.Cantor.Queries
open R5ZStableScanY (line line_ok)
open R5TriProbe (L)
open Heads (Forward Backward fromY fromBT)
open LiftRun (toB toY)
open Site (ySite bSite)
open R5ZHeadWF (yFace bFace)
open R5Translator (EqualRank)
open BTBMS (Forest)
open Weak (Word)

/-- 单根且两条尾均空时，复原用的预算从源树高度取得。 -/
theorem singleton {α β : Type} [LinearOrder α] [LinearOrder β]
    {A : Site α} {D : Site β} {N : Names α} {M : Names β}
    {S H : α → Prop} {T J : β → Prop} {x : α} {y : β} {g : BlockMap α β}
    (a : A.Source N S H) (b : D.Source M T J) (emp : A.Empty D)
    (u : S x) (v : T y)
    (p : A.tree x = .node x (.tail A.empty) (.tail A.empty))
    (q : D.tree y = .node y (.tail D.empty) (.tail D.empty))
    (e : ∀ f, A.q.applyBlock g f x = some y) : A.letter D g x [] = some y := by
  have l := a.height_le u
  rw [p] at l
  change 2 ≤ A.size x at l
  unfold Site.letter Site.direct
  rw [p]
  generalize A.size x = n at l ⊢
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' l
  have h := b.recover y v (n+2) (by rw [q];exact l)
  rw [q] at h
  unfold Site.Empty at emp
  simp only [Named.mapAt,Named.mapStep,e,emp,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def,Option.map_some,h]

variable {k : ℕ} {r : Forward} {s : Backward}

/-- 实际调用点。压号不改变两头，任意回调包括失败时均按稳定分支返回。 -/
theorem entry (k : ℕ) (r : Forward) (s : Backward) :
    yFace.Fin (line k) ∧ bFace.Fin (headB k) ∧
    R5ZStableY.stable (line k) = true ∧ R5ZStableBT.stable (headB k) = true ∧
    weak.calls [1,k+3] = [] ∧ ordinary.calls (L k) = [] ∧
    yFace.dense (line k) = some (line k) ∧ bFace.dense (headB k) = some (headB k) ∧
    toB r (line k) = (r (line k)).filter R5ZStableBT.stable ∧
    toY s (headB k) = (s (headB k)).filter R5ZStableY.stable := by
  obtain ⟨u,a⟩ := line_ok k
  have v := finiteB k
  have b := stableB k
  refine ⟨u,v,a,b,?_,?_,?_,?_,LiftRun.terminalY r a,LiftRun.terminalB s b⟩
  · rw [calls,blocksY,List.flatMap_singleton,supportY]
  · rw [calls,blocksB,List.flatMap_singleton,supportB]
  · apply Heads.weak_model.law.identity _ u.1
    change ∀ x ∈ weak.support (line k), _
    rw [supportY];simp
  apply Heads.ordinary_model.law.identity _ v.1
  change ∀ x ∈ ordinary.support (headB k), _
  rw [supportB];simp

theorem toB_head (e : r (line k) = some (headB k)) : toB r (line k) = some (headB k) := by
  rw [LiftRun.terminalY _ (line_ok k).2,e,Option.filter_some,stableB];rfl

theorem toY_head (e : s (headB k) = some (line k)) : toY s (headB k) = some (line k) := by
  rw [LiftRun.terminalB _ (stableB k),e,Option.filter_some,(line_ok k).2];rfl

theorem letterY (e : r (line k) = some (headB k)) :
    Heads.letterY (toB r) (line k) [] = some (headB k) := by
  apply singleton Site.weak_source Site.ordinary_source Site.weak_empty
    (R5ZYFirst.native_iff.mpr (line_ok k).1.1.1) (supplied k) (treeY k) (treeB k)
  exact LiftRun.empty_head Heads.weak_model Heads.ordinary_model (line_ok k).1.1 (realB k)
    (supportY k) (supportB k) (toB_head e)

theorem letterB (e : s (headB k) = some (line k)) :
    Heads.letterB (toY s) (headB k) [] = some (line k) := by
  apply singleton Site.ordinary_source Site.weak_source Site.ordinary_empty
    (supplied k) (R5ZYFirst.native_iff.mpr (line_ok k).1.1.1) (treeB k) (treeY k)
  exact LiftRun.empty_head Heads.ordinary_model Heads.weak_model (realB k) (line_ok k).1.1
    (supportB k) (supportY k) (toY_head e)

theorem fixedY (k : ℕ) : Fixed Y [1,k+3] := by
  change Fixed Y (Pairs.seed k);rw [Fixed,Pairs.score,R5PointWeak.seed_fixed]

theorem fixedB (k : ℕ) : Fixed B (L k) := R5ZSiteTwo.right_fixed (R5Z.Scale.seed k) (fixedY k)

def send (r : Forward) := weak.convert (Heads.letterY (toB r)) R5ZSupportBT.joinLetters
def back (s : Backward) := ordinary.convert (Heads.letterB (toY s)) R5Z.YRestore.restoreY

theorem send_seed (e : r (line k) = some (headB k)) : send r [1,k+3] = some (L k) :=
  minimum weak_step forests (fixedY k) (fixedB k) 1 (blocksY k) (blocksB k) (supportY k) (letterY e)

theorem back_seed (e : s (headB k) = some (line k)) : back s (L k) = some [1,k+3] :=
  minimum ordinary_step words (fixedB k) (fixedY k) 1 (blocksB k) (blocksY k) (supportB k) (letterB e)

theorem termY (k : ℕ) : (Codec.words.read [1,k+3]).term = .atom [1,k+3] := by
  obtain ⟨s,_,e,_,_⟩ := R5Z.Scale.seed k
  rw [← e]
  apply Normal.unique Y.identify (Codec.words_ok.read s).1
  · apply Normal.leaf
    rw [e];exact fixedY k
  exact (Codec.words_ok.read s).2.trans (Y.read s).symm

theorem termB (k : ℕ) : (Codec.forests.read (L k)).term = .atom (L k) := by
  obtain ⟨_,t,_,e,_⟩ := R5Z.Scale.seed k
  rw [← e]
  apply Normal.unique B.identify (Codec.forests_ok.read t).1
  · apply Normal.leaf
    rw [e];exact fixedB k
  exact (Codec.forests_ok.read t).2.trans (B.read t).symm

/-- 两次 `move` 分别在原始词项上运行。反向还通过正向重检。 -/
theorem exchange {x : Word} {y : Forest} (a : EqualRank x y)
    (h : Across (fun u v => send r u = some v ∧ back s v = some u)
      (Codec.words.read x).term (Codec.forests.read y).term) :
    fromY (toB r) x = some y ∧ fromBT (toB r) (toY s) y = some x := by
  obtain ⟨u,v,rfl,rfl,_⟩ := a
  have e : checkY (Heads.letterY (toB r)) u.val.val = some v.val.val := by
    rw [checkY,if_pos ((Weak.valid_iff _).mpr ⟨u,rfl⟩)]
    exact Codec.forests_ok.apply_move (z:=v) (h.sub fun _ _ t => t.1)
  exact ⟨e,checked.mpr ⟨Codec.words_ok.apply_move (z:=u) (h.reverse.sub fun _ _ t => t.2),e⟩⟩

theorem outer (e : r (line k) = some (headB k)) (f : s (headB k) = some (line k)) :
    fromY (toB r) [1,k+3] = some (L k) ∧ fromBT (toB r) (toY s) (L k) = some [1,k+3] ∧
      EqualRank [1,k+3] (L k) := by
  have a := R5Z.Scale.seed k
  refine and_assoc.mp ⟨exchange a ?_,a⟩
  rw [termY,termB];exact .entry ⟨send_seed e,back_seed f⟩
end R5ZStableSeeds
