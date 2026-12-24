import R5WEquality

/-! 普通 BTBMS 默认基本列。森林内部的父号从零起算。 -/
set_option autoImplicit false
namespace R5WEqualityWindow
open R4Validity WeakE R5WReselectReview
noncomputable section

/-- 地址 3211 的第 n 项。 -/
abbrev term (n : ℕ) : BTBMS.Std := read (layer n)

theorem forest (n : ℕ) : (term n).val = BTBMS.Tree.node [[],[(0,.node
    (List.replicate (n+1) [(1,.empty),(1,.empty)]))]] := by
  apply enc_injective
  rw [term,read_eq]
  simp only [enc_node,col,cell,List.map_cons,List.map_nil,List.map_replicate,enc_empty]
  rfl

theorem expand (n : ℕ) : BTBMS.expand point.val n = some (term n).val := by
  have h := fs_eq (BTBMS.Closure.std_inL point.property) n
  rw [point_code,expandF] at h
  obtain ⟨x,e,c⟩ := Option.map_eq_some_iff.mp h.symm
  exact e.trans (congrArg some (enc_injective (c.trans (read_eq (layer n)).symm)))

/-- 保留原算子的整条生成路径，最后一步下标任意。 -/
theorem path (n : ℕ) : (((BTBMS.expand (BTBMS.seed 3) 2).bind (fun x => BTBMS.expand x 1)).bind
    (fun x => BTBMS.expand x 1)).bind (fun x => BTBMS.expand x n) = some (term n).val := by
  rw [R5WEquality.expand3211,Option.bind_some]
  exact expand n

theorem first : (((BTBMS.expand (BTBMS.seed 3) 2).bind (fun x => BTBMS.expand x 1)).bind
    (fun x => BTBMS.expand x 1)).bind (fun x => BTBMS.expand x 0) =
    some (.node [[],[(0,.node [[(1,.empty),(1,.empty)]])]]) := by
  rw [path,forest]
  rfl

theorem earlier (n : ℕ) : BTBMS.Std.lt (term n) point :=
  (read_lt_iff _ _).mpr (Fn_lt_F n)

theorem step (n : ℕ) : BTBMS.Std.lt (term n) (term (n+1)) :=
  (read_lt_iff _ _).mpr (Fn_lt_succ n)

/-- 严格覆盖全标准域中低于 3211 的每一点，并给出下标的语法上界。 -/
theorem cofinal (x : Cut) : ∃ n, 1 ≤ n ∧ n ≤ BTBMS.Scan.mu x.val.val + 1 ∧
    BTBMS.Std.lt x.val (term n) := by
  have p : point.val = BTBMS.Tree.node [[],[(0,.node [[(1,.empty),(1,.empty)],[(2,.empty)]])]] := by
    apply enc_injective
    rw [point_code]
    simp only [enc_node,col,cell,List.map_cons,List.map_nil,enc_empty]
    rfl
  obtain ⟨n,y,a,b,h,l⟩ := BTBMS.Closure.cofinal_bound x.val.property
    (BTBMS.Closure.std_inL point.property) x.property (by rw [p]; decide)
  rw [expand] at h
  cases Option.some.inj h
  exact ⟨n,a,b,l⟩

end
end R5WEqualityWindow
