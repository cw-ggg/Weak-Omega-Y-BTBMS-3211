import R4AdjacentGenerated
import R4LowerChecks
import R4PrefixArchive
import R4PrefixChecks
import R4SpliceChecks
import R4WriteArchive
import R4WriteDirect

/-!
# 普通 BTBMS 对弱岩浆 ω-Y 的上界

`makeCut`、`cutPath`、`simulation` 无良序前提。`window` 只要求截至 `E` 的
生成式闭初段为良序。`rank` 取严格初段序型。`stack` 即地址 3211 的 `F`，
这里得到的是 ω-Y ≤ rank F，未判定这里能否取等。
-/
set_option autoImplicit false
namespace R4Cut
open WeakE WeakE.Cover
open TBMSY.BTBMS.NER

/-- 相邻父条件与写入能力都由普通规则导出。维数允许为零。 -/
theorem prepare (D : Nat) : Search.CanPrepare D :=
  R4Adjacent.prepare D Write.writeAt_direct

theorem makeCut (D : Nat) : MakeCut D :=
  R4Splice.makeCut_of_search (prepare D)

/-- 除了严格小于原式，还给出从原式到切割结果的非空原生路径。 -/
theorem cutPath (D : Nat) (X : Segment) (x c n : Nat) (β : List Letter)
    (shape : Shape X) (width : X.val.columns.length = x + 1)
    (left : c < x) (pos : 0 < n) (control : Control X x c β) :
    ∃ Y : Segment, Relation.TransGen Raw.Step Y.val X.val ∧ prior Y X ∧ Cut D X Y x c n β :=
  R4Splice.prepared_step shape width left pos
    (R4Splice.prepare_of_search (prepare D) X x c β shape width left control)

/-- 用实际由 F[D] 生成的 A_D 作起点，对任意非空源式及任意基本列指标下降。 -/
def simulation (D : Nat) : Simulation D where
  label := Label D
  lower := Cover.lower (makeCut D)
  seedBelow := ⟨Write.Seed.point D, seed_below (Write.Seed.generated_A_D D)⟩

section
variable [IsWellOrder Segment prior]

/-- 每个固定维数都严格低于自己的层。 -/
theorem layerBound (D : Nat) : OmegaY.PTO.b D < rank (layer D) :=
  seed_bound (simulation D)

/-- 秩比较的唯一额外前提是生成式闭初段的良序性。 -/
theorem window : OmegaY.PTO.omegaType ≤ rank stack ∧
    rank stack < rank first ∧ rank first < rank topPoint :=
  weak_window fun D _ => ⟨simulation D⟩

theorem strict : OmegaY.PTO.omegaType < rank topPoint :=
  (window.1.trans_lt window.2.1).trans window.2.2
end

#check window
#print axioms prepare
#print axioms makeCut
#print axioms cutPath
#print axioms simulation
#print axioms layerBound
#print axioms window
#print axioms strict
end R4Cut
