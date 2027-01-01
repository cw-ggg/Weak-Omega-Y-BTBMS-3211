import R5ZPhysStrictCap

/-! 仅在本位存在后续最低列、第一欠额晚于 Q 时回查旧根。
    最高上限只比旧根第一孩子的整首段。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {E F : Forest} {c o : ColAddr} {x p q i k : ℕ} {Q : List Key}
    {S : Stack} {C u : Column} {log : List (List Key × Forest)}

def firstBill (x : ℕ) (c : Column) : List Key :=
  keys ((priceRow (x+1) c).takeWhile (fun a => a.1 == x))

def ActualCap (x : ℕ) (u : Column) (F : Forest) : Prop :=
  ∀ j, mark (priceRow x u) = some j → ∀ v, F.cols.head? = some v →
    firstBill x v ≤ due (priceRow x u) j

theorem prefix_first {v : Column} (t : bill x Q <+: priceRow (x+1) v) : Q <+: firstBill x v := by
  obtain ⟨W,r⟩ := t
  have k : ∀ a ∈ bill x Q, (a.1 == x) = true := by
    intro a u
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp u;exact beq_self_eq_true _
  rw [firstBill,← r,List.takeWhile_append_of_pos k,keys_append,keys_bill]
  exact List.prefix_append _ _

theorem ActualCap.top (a : ActualCap x u F) : TopAt x u F := by
  intro j m v L eq U t
  obtain ⟨V,h⟩ := prefix_first t
  exact ((OY.pre_le U V).trans_eq h).trans (a j m v (by rw [eq];rfl))

/-- 单次后续费用见证。已无对中间和晚外号分支的最高额排除要求。 -/
structure LaterCut (E : Forest) (c o : ColAddr) (x i : ℕ) : Prop where
  cap : ActualCap x (raw E o) (body E o)
  direct : (parents E c)[0]? = some x → ∀ j, mark (row E o) = some j →
    due (row E o) j ≠ query E c (i+1)
  localReply : Local (visible E o) (raw E o :: (body E o).cols)
  active : Public (visible E o ++ raw E o :: (body E o).cols) x

theorem cut_reduced (std : IsStd E) (s : StackAt E c S) (get : E.colAt c = some C)
    (r : c.resolve 0 x = some o) (e : Exit S C i x) (n : Needed S C i x)
    (steps : Undoes x (body E o) log)
    (later : ∀ u, nextMin S.length C = some u → Cleared (row E c) (query E c (i+1)) →
      LaterCut E c o x i) :
    PhysBT.Bound x (body E o) log S C i (forest (closeLevel S.length C)) := by
  cases h : nextMin S.length C with
  | none => rw [close_eq,h];exact empty_le_D3 _
  | some a =>
    apply cut_history std s get r e steps
    intro t
    have u := later _ h t
    exact ⟨u.cap.top,no_top_equal std s get r e n u.cap.top u.direct,u.localReply,u.active⟩

/-- 本列原先已闭合并公用时，可直接用完整后体。 -/
theorem cut_intact (std : IsStd E) (s : StackAt E c S) (get : E.colAt c = some C)
    (r : c.resolve 0 x = some o) (e : Exit S C i x) (steps : Undoes x (body E o) log)
    (localReply : Local S (C :: (body E c).cols))
    (active : Public (S ++ C :: (body E c).cols) S.length) :
    PhysBT.Bound x (body E o) log S C i (forest (closeLevel S.length C)) :=
  (closed_here localReply active).trans (source_history std s get r e steps)

end R5Z.Phys
