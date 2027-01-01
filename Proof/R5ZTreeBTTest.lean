import R5ZTreeBT

/-! 仅检查这些具体输入的运算结果，不假设它们已许可。 -/
namespace R5ZTreeBT.Test
open BTBMS R5ZFan R5ZBTZone R5ZZoneBTRun
open R5Z.Cantor (Named)

def small : Forest := .node [doubleRoot]
def sample : Forest := .node [doubleRoot,pair 1,bare 2,pair 1,bare 1]
def deep : Forest := .node [doubleRoot,pair 1,pair 2,bare 3,bare 2,bare 1]
def inner : Forest := .node [doubleRoot,[(1,.node [bare 2,bare 2]),(1,.empty)],bare 2,pair 1,bare 4]
#guard head sample == small
#guard (layer sample).kids == [.node [doubleRoot,bare 1],small]
#guard (layer sample).val == rootBT
#guard (layer deep).kids == [.node [doubleRoot,pair 1,bare 2,bare 1]]
#guard (Named.scanAt 8 (tree deep)).1 == [small,small,small]
#guard (Named.scanAt 8 (tree deep)).2 == [rootBT,rootBT,rootBT,.empty]
#guard (Named.scanAt 8 (packet (layer sample))).2 == [rootBT,.empty,rootBT]
#guard R5ZTreeBT.pack (width small+1) (tree small) == small
#guard R5ZTreeBT.pack (width deep+1) (tree deep) == deep
#guard R5ZTreeBT.pack (width sample+1) (tree sample) == sample
#guard R5ZTreeBT.pack (width inner+1) (tree inner) == inner
#guard ((packets sample).map (back (depth sample))).map Layer.kids == (lifted sample).2.map Layer.kids
#guard ((packets deep).map (back (depth deep))).map Layer.val == (lifted deep).2.map Layer.val
#guard (raiseHead small).bind (lowerHead (depth small) (book small)) == some small
#guard (raiseHead sample).bind (lowerHead (depth sample) (book sample)) == some sample
#guard (raiseHead deep).bind (lowerHead (depth deep) (book deep)) == some deep
#guard (raiseHead inner).bind (lowerHead (depth inner) (book inner)) == some inner
end R5ZTreeBT.Test
