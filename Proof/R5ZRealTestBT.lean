import R5ZBTFirst
import R5ZZoneBTRunHead

/-! 在实支撑处只检验一次补接表的原生性。输入是任意相对森林。 -/
namespace R5ZRealTestBT
open BTBMS BTBMS.Scan R5ZFan R5ZSupportBT
open R5ZBTZone (bare)
open R5ZZoneBTRun (RealHead pair)
variable {d : Forest}

/-- 最小许可给出必要性。反向从原生的补接表取前缀，即可恢复实际许可。 -/
theorem supplied_iff : Supplied d ↔
    DoubleBlock d ∧ Strong (support d) ∧ Native (adjoin (support d) d) := by
  constructor
  · intro h
    obtain ⟨x,⟨e,⟨⟨y,a⟩,_⟩⟩,_⟩ := R5ZBTFirst.least h
    exact ⟨h.1,h.strong,y,by rw [e,a.2.2]⟩
  rintro ⟨p,s,y,e⟩
  have k := congrArg Tree.cols e.symm
  rw [adjoin,Tree.cols] at k
  obtain ⟨x,t,_⟩ := prefix_cut k
  rw [R5ZPaste.node_cols] at t
  rw [← t] at s e
  exact R5ZPaste.supplied_iff.mpr ⟨p,x,y,(R5ZPaste.install s p e).1⟩

/-- 检查双裸块、支撑形状和原生补接表，允许有低孩子。 -/
def supplyTest (d : Forest) : Bool :=
  decide (DoubleBlock d) &&
    (let s := support d
     decide (R5ZPaste.plain s) && R5ZPaste.check (adjoin s d))

theorem iff_supplied : supplyTest d = true ↔ Supplied d := by
  simp only [supplyTest,Bool.and_eq_true,decide_eq_true_eq,R5ZPaste.plain_iff,
    R5ZPaste.check_iff,supplied_iff]

/-- 先排除外层尾列中的两种低孩子，再查供应。 -/
def test (d : Forest) : Bool :=
  decide (bare 1 ∉ d.cols.tail ∧ pair 1 ∉ d.cols.tail) && supplyTest d

theorem iff_real : test d = true ↔ RealHead d := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq,iff_supplied]
  exact and_comm

/-- 接受时所查补接表的原子数至多为原输入的两倍。 -/
theorem size_bound (h : supplyTest d = true) : mu (adjoin (support d) d) ≤ 2 * mu d := by
  have k := (iff_supplied.mp h).small
  rw [adjoin,mu_app,mu_cols,mu_cols,shift,mu_map,two_mul]
  exact Nat.add_le_add_right k _
end R5ZRealTestBT
