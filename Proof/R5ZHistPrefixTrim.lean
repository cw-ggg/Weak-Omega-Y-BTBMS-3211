import R5ZHistPrefixTravel
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}

theorem receiptShift (h : Sync w d g j m v) : receipt j v j.s = move w d (receipt g m g.s) := by
  rw [← price_eq v.z,receipt_row h.right (List.prefix_refl _),h.prices,receipt_row h.left (List.prefix_refl _),
    ← moved_bill,h.keysEq,shiftVal,if_pos h.base,h.pos]

theorem movePrefix (w d : ℕ) (a c : Column) :
    tokens (move w d a) <+: tokens (move w d c) ↔ tokens a <+: tokens c := by
  have same (a c : Column) : tokens a <+: tokens c ↔ a <+: c := by
    simp only [List.prefix_iff_eq_take,tokens,List.length_map,← List.map_take]
    exact tokens_inj.eq_iff
  rw [same,same,List.prefix_iff_eq_take,List.prefix_iff_eq_take]
  have inj : Function.Injective (move w d) := by
    intro a b y
    have z : shift w d (forest [a]) = shift w d (forest [b]) := by rw [Phys.shift_cols,Phys.shift_cols,List.map_singleton,List.map_singleton,y]
    exact (List.cons.inj (Tree.node.inj (shift_inj _ _ z))).1
  simp only [move,mapCol_eq_map,List.length_map,← List.map_take]
  simpa only [move,mapCol_eq_map] using inj.eq_iff (a := a) (b := c.take a.length)

theorem aheadShift (h : Sync w d g j m v) (c : Column) :
    ahead j v (tokens (move w d c)) ↔ ahead g m (tokens c) := by
  rw [ahead,ahead,receiptShift h,Protect.Later,Protect.Later,movePrefix]
  apply and_congr_left'
  have eq (a b : Column) : single a ≤ single b ↔ tokens a ≤ tokens b := (board_le [a] [b]).trans singleton_le
  rw [← not_le,← not_le,← eq,single_moved,eq]

theorem trimShift (h : Sync w d g j m v) (P : Stack) :
    ∃ R, trim g m (board P) = board R ∧ trim j v (board (P.map (move w d))) = board (R.map (move w d)) := by
  induction P generalizing m v with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons a P ih =>
    simp only [List.map_cons,board,trim_cons]
    by_cases f : ahead g m (tokens a)
    · obtain ⟨R,t,u⟩ := ih (h.after a)
      rw [if_pos f,if_pos ((aheadShift h _).mpr f)]
      exact ⟨a::R,congrArg (_ :: ·) t,congrArg (_ :: ·) u⟩
    rw [if_neg f,if_neg (mt (aheadShift h _).mp f)]
    exact ⟨[],rfl,rfl⟩
end R5Z.HistPrefix
