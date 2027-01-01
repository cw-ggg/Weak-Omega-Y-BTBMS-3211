import R5ZZoneBTRun
open BTBMS R5ZFan R5ZBTZone R5ZZoneBTRun
#guard (values (.node [doubleRoot,bare 1,bare 1])) == [.node [[],[]]]
#guard (lifted (.node [doubleRoot,pair 1,bare 2,bare 1])).2.map Layer.val == [rootBT]
#guard (lifted (.node [doubleRoot,pair 1,bare 2,bare 1])).2.map Layer.kids == [[.node [doubleRoot,bare 1]]]
#guard (lifted (.node [doubleRoot,pair 1,bare 2,bare 1])).1.cols == [[],[(-1,.empty)]]
#guard install true (lifted (.node [doubleRoot,pair 1,bare 2,bare 1])) == some (.node [doubleRoot,pair 1,bare 2,bare 1])

/-! 下面只检验操作语义；具体样例不预设字母许可。 -/
namespace R5ZZoneBTRun.Test

def before : Forest := .node [doubleRoot,[(1,.node [bare 2,bare 2]),(1,.empty)],
    bare 2,bare 2,pair 1,bare 5]
def after : Forest := .node [doubleRoot,[(1,.node [bare 2]),(1,.empty)],bare 2,pair 1,bare 4]

#guard values before == [.node [[],[]],.node [[],[]],rootBT]
#guard (zones before).1.cols == [[],[(0,.empty),(0,.empty)],[(1,.node [[(-3,.empty)]]),(1,.empty)],
    [(-3,.empty)],[(1,.empty),(0,.empty)],[(-4,.empty)]]
#guard replace before [rootBT,rootBT,rootBT] == some after
#guard (zones after).1.cols == (zones before).1.cols
#guard replace after (values before) == some before
#guard replace before [rootBT,rootBT] == none
#guard replace before [rootBT,rootBT,rootBT,rootBT] == none
#guard renameMap [] before == some before
end R5ZZoneBTRun.Test
