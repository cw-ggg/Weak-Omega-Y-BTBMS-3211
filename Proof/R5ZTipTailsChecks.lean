import R5ZTipTailsAlphabet
import R5ZRaiseDescBTTest

namespace R5ZTipTails.Checks
open R5Z.Cantor.Codec (words forests)
open R5ZRaiseDescBT.Example (spare)
open R5ZTipStruct
open R5Z.Cantor.Weak (Word)
open BTBMS (Forest)
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000

/-- 一枚旧叶的下标为 1。两侧支撑的长度均为 1，起点均为 2。 -/
theorem sparse :
    R5ZZoneYRun.supportLeaves [4,8,9,11,11] = [words.tag 1] ∧
    R5ZZoneBTRun.supportLeaves spare = [forests.tag 1] ∧
    words.resolveWidth (R5ZZoneYRun.names [4,8,9,11,11]) = some 2 ∧
    forests.resolveWidth (R5ZZoneBTRun.values spare) = some 2 ∧
    (R5ZZoneYRun.supportLeaves [4,8,9,11,11]).mapM (words.moveSmall forests) =
      some (R5ZZoneBTRun.supportLeaves spare) := by decide +kernel

theorem repeats :
    let xs := [words.tag 3,[],words.tag 0,words.tag 3]
    let ys := [forests.tag 3,BTBMS.Tree.empty,forests.tag 0,forests.tag 3]
    (words.directory xs).filterMap words.index = [0,3] ∧
    (forests.directory ys).filterMap forests.index = [0,3] ∧
    xs.mapM (words.changeSmall forests) = some ys ∧ ys.mapM (forests.changeSmall words) = some xs ∧
    words.resolveWidth xs = some 4 ∧ forests.resolveWidth ys = some 4 ∧
    words.resolveWidth [[]] = some 0 := by decide +kernel

/-- 直接走 `forest → cross → change`。内头与压头算法任取，实际尾均非空。 -/
theorem packet (a : Codec Word) (b : Codec Forest) (f : Word → Option Forest)
    (g : Forest → Option Word) :
    let p : Pass Word Forest := ⟨words.changeSmall forests,f⟩
    let q : Pass Forest Word := ⟨forests.changeSmall words,g⟩
    let low : Tree Word := .mk .dual (.mk [] (words.tag 1))
    let high : Tree Forest := .mk .dual (.mk [] (forests.tag 1))
    resolveTrees a b p [4,8,9,11,11] 2 [low] = some ([],[high]) ∧
      resolveTrees b a q spare 2 [high] = some ([],[low]) ∧
      resolveTrees a b p [4,8,9,11,11] 1 [low] = none := ⟨rfl,rfl,rfl⟩

open R5ZHeadWF (yFace bFace)

theorem finite_of_real (u : yFace.real [4,8,9,11,11]) (v : bFace.real spare) :
    yFace.Fin [4,8,9,11,11] ∧ bFace.Fin spare := by
  refine ⟨⟨u,?_⟩,⟨v,?_⟩⟩
  · intro x m
    change x ∈ R5ZZoneYRun.supportLeaves [4,8,9,11,11] at m
    rw [sparse.1] at m
    exact ⟨1,List.mem_singleton.mp m⟩
  intro x m
  change x ∈ R5ZZoneBTRun.supportLeaves spare at m
  rw [sparse.2.1] at m
  exact ⟨1,List.mem_singleton.mp m⟩

end R5ZTipTails.Checks
