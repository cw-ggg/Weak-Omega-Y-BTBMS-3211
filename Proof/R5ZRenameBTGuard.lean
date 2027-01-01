import R5ZRenameBTLocate

/-! 检验首材料的固定参照没有弱区，故所有实头换名保持该界。 -/
set_option maxHeartbeats 1800000
namespace R5ZRenameBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun

open R5WEqualityWindow (term forest)
variable {R : Forest → Forest → Prop} {s : Forward} {f : ℕ → ℕ} {n : ℕ}

def stairs (m : ℕ) : List Column := List.replicate m [(2,.empty),(2,.empty)]
def guard (m : ℕ) : Forest := .node [doubleRoot,[(1,.node (stairs (m+1)))]]

theorem stairs_aligned (m : ℕ) (l : Live s 2) (z : f 2 = 2) : Align R s s f n (stairs m) (stairs m) := by
  induction m generalizing s f n with
  | zero => exact .nil
  | succ m ih =>
    have u := ih (n:=n+1) (s:=s ++ [some n]) (f:=extend s s f) (l.append _) (by rw [extend,if_pos l.lt,z])
    let es : Slots := [(2,.empty,.empty),(2,.empty,.empty)]
    have b : dst f es = src es := by simp [dst,src,es,z]
    have e := Align.keep es (by rfl) (by rw [b];rfl) (by simp [es,l])
      (by simp [es];exact Align.nil) u
    rw [b] at e;exact e

theorem aligned_guard (m : ℕ) : Align R [some 0] [some 0] id 1 (guard m).cols (guard m).cols := by
  refine .keep [(0,.empty,.empty),(0,.empty,.empty)] rfl rfl ?_ ?_ ?_
  · simp;exact ⟨0,rfl⟩
  · simp;exact .nil
  refine .keep [(1,.node (stairs (m+1)),.node (stairs (m+1)))] rfl rfl ?_ ?_ .nil
  · simp;exact ⟨1,rfl⟩
  simp only [List.forall_mem_singleton]
  exact stairs_aligned _ ⟨2,rfl⟩ rfl

variable {x y : Forest} {S : List Forest} {g : Map}

theorem guard_le (p : DoubleBlock x) (m : ℕ) : primary x ≤ (term m).val ↔ x ≤ guard m := by
  have h : (term m).val.cols.head? = some [] := by rw [forest];rfl
  have eq : guard m = .node (doubleRoot :: (shift 0 1 (.node (term m).val.cols.tail)).cols) := by
    rw [forest,shift_succ,Tree.cols,List.tail_cons,guard,stairs]
    simp only [Tree.map,Tree.cols,treeMapCols_eq_map,treeMapCol_eq_map,List.map_replicate,List.map_cons,
      List.map_nil,Tree.empty]
  obtain ⟨cs,k⟩ := p.start
  rw [primary,material_le h,eq]
  conv_rhs => lhs;rw [← R5ZPaste.node_cols x]
  rw [k,List.tail_cons]
  have a := R5ZPaste.app_le (ds:=cs) (es:=(shift 0 1 (.node (term m).val.cols.tail)).cols) [doubleRoot]
  rw [R5ZPaste.node_cols] at a;exact a.symm

theorem guard_fixed (p : DoubleBlock x) (r : Result S g x y) (v : R5Z.Cantor.Table.Valid R5Z.Cantor.B.score S)
    (h : On S g) (m : ℕ) : primary x ≤ (term m).val ↔ primary y ≤ (term m).val := by
  have o : Preserves (Related S g) := fun _ _ _ _ l t => Related.lt h v l t
  have k := board_cmp.mpr (compare_all o r.aligned root_link (aligned_guard m))
  simp only [R5ZPaste.node_cols] at k
  rw [guard_le p,guard_le (shape r p).1,← not_lt,← not_lt,k.gt]
end R5ZRenameBT
