import R5ZRealTestBT
import R5ZPasteBoundary

/-! 分别检验最小双裸、非平凡支撑、外层低孩子和非法父号。 -/
namespace R5ZRealTestBT.Boundary
open BTBMS BTBMS.Scan R5ZFan R5ZSupportBT
open R5ZBTZone (bare)
open R5ZZoneBTRun (pair)

/-- 从根的帽得到最小正例。 -/
theorem first : test (.node [doubleRoot]) = true := by
  obtain ⟨x,e,s⟩ := R5ZBTAdmit.root_exists
  apply iff_real.mpr
  refine ⟨⟨by decide,.inr ⟨x,s,?_,?_⟩⟩,by decide,by decide⟩ <;> rw [e] <;> decide

/-- 此例的最大材料原生且严格支撑为空，补接仍不合法。 -/
theorem hidden : test R5ZPaste.hidden = false := by
  exact Bool.eq_false_iff.mpr fun h => R5ZPaste.hidden_supply (iff_real.mp h).1

/-- 低孩子可有供应，却不能留在实头的外层尾列。 -/
theorem low : supplyTest R5ZPaste.small = true ∧ test R5ZPaste.small = false := by
  obtain ⟨x,e,s⟩ := R5ZBTAdmit.root_exists
  obtain ⟨y,r⟩ := R5ZPaste.small_at_root s e
  refine ⟨iff_supplied.mpr ⟨R5ZPaste.small_block,.inl ⟨x,y,?_⟩⟩,by decide⟩
  exact (R5ZPaste.install s R5ZPaste.small_block r).1

-- 编译时执行实际布尔程序，包括非空价和非根支撑。
#guard !test Tree.empty
#guard !test (.node [lowRoot])
#guard !test (.node [doubleRoot,doubleRoot])
#guard test (.node [doubleRoot])
#guard supplyTest (.node [doubleRoot,bare 1]) && !test (.node [doubleRoot,bare 1])
#guard supplyTest (.node [doubleRoot,pair 1]) && !test (.node [doubleRoot,pair 1])
#guard !test R5ZPaste.bad && !test R5ZPaste.hidden
#guard test (.node [doubleRoot,[(1,.empty),(1,.empty)],bare 2])
#guard let d : Forest := .node [doubleRoot,[(1,.node [bare 2]),(1,.empty)]]
       mu (support d) == 4 && test d
end R5ZRealTestBT.Boundary
